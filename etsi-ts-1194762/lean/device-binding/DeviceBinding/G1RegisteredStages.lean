-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1FourHybrid
import DeviceBinding.G1BbsMixedPrivacy
import DeviceBinding.G1DateWide
import DeviceBinding.G1PseudonymWide
import DeviceBinding.G1DevicePrivacy

/-! # The registered four-entry stage simulation on one mixed oracle cache -/

namespace DeviceBinding.AcceptedTranscript.G1

open G2 CanonicalFourSlot Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}

private abbrev DateProof := Agm.Range.Proof BLSScalar BlsG1
private abbrev PmProof (k : Nat) := Pseudonym.Proof BLSScalar k

/-- Public stage inputs obtained from one commitment vector. The issuer
exponent is supplied separately to the BBS simulator. -/
structure RegisteredStagePublic (L N U k : Nat) (Tom : Type) (cfg : TransferConfig) where
  bbs : BbsPublic L N U
  dateCfg : DateRangePortConfig N
  dateCyclic : Function.Bijective (fun r : BLSScalar => r • bbs.request.pedersen.Y1)
  dateStatement : DateRangePortStatement
  pseudonymCfg : PolynomialPseudonymPortConfig N k
  pseudonymStatement : PolynomialPseudonymPortStatement k
  deviceCodec : SharedBitWirePrivacy.PointEncoding BlsG1 Tom
  deviceContext : SharedBitLocalPrivacy.Context BlsG1 Tom cfg

namespace RegisteredStagePublic

variable (p : RegisteredStagePublic L N U k Tom cfg)

abbrev DeviceReply := DeviceAnswer .sharedBit p.deviceContext.stmt.commitments.length cfg.reps cfg.bc
abbrev DeviceView := SharedBitLocalPrivacy.View BlsG1 Tom p.deviceContext.stmt.commitments.length
abbrev Output := BbsStageOutput L N × DateProof × PmProof k × p.DeviceView

def bbsBase : BbsVectorPrivacy.Nonzero BlsG1 :=
  ⟨p.bbs.request.pedersen.Y1, fun hz => by
    have eq : (0 : BLSScalar) = 1 := p.dateCyclic.injective (by simp [hz])
    exact zero_ne_one eq⟩

noncomputable def dateStage : ScalarRun p.DeviceReply (Option DateProof) :=
  dateSim p.dateCfg p.bbs.request.pedersen p.dateStatement p.dateCyclic

noncomputable def pseudonymStage : ScalarRun p.DeviceReply (Option (PmProof k)) :=
  pseudonymSim p.pseudonymCfg p.bbs.request.pedersen p.pseudonymStatement

variable [AddCommGroup Tom] [Module TomScalar Tom]

noncomputable def deviceStage : ScalarRun p.DeviceReply (Option p.DeviceView) :=
  SharedBitWirePrivacy.simMixedStage p.deviceCodec p.deviceContext

/-- Simulate all four entries using only the public stage inputs and the
honest issuer's exponent, with aborts and their resulting caches visible. -/
noncomputable def sim (base : BbsVectorPrivacy.Nonzero BlsG1) (issuerExponent : BLSScalar) :
    ScalarRun p.DeviceReply (Option p.Output) :=
  fourAttempts (p.bbs.stageSim base issuerExponent) (fun _ => p.dateStage)
    (fun _ _ => p.pseudonymStage) (fun _ _ _ => p.deviceStage)

end RegisteredStagePublic

/-- Read the public inputs of the holder's registered stage configuration. -/
def registeredStagePublic (h : FourEntryHolderConfig L N U k Tom cfg) :
    RegisteredStagePublic L N U k Tom cfg :=
  ⟨h.bbsPublic, h.dateCfg, h.dateCyclic, h.dateStatement, h.pseudonymCfg, h.pseudonymStatement,
    h.deviceCodec, h.deviceContext⟩

variable (h : FourEntryHolderConfig L N U k Tom cfg)
variable [AddCommGroup Tom] [Module TomScalar Tom]

/-- Draw the registered DATE tape independently from 48-octet words and
lift the total DATE proof into the abort-aware four-entry sequence. -/
noncomputable def registeredDateWide : ScalarRun h.DeviceReply (Option DateProof) :=
  fun cache => (fun o => (some o.1, o.2)) <$>
    (dateWide h.dateCfg h.request.pedersen h.dateStatement h.dateCyclic h.dateOpening).run cache

/-- Run the real wide BBS, DATE and PM stages and the real device holder in
the registered order. Every stage runs on the cache its predecessor returns. -/
noncomputable def registeredReal : ScalarRun h.DeviceReply (Option h.Output) :=
  fourAttempts h.bbsWideStage (fun _ => registeredDateWide h)
    (fun _ _ => h.pseudonymStage) (fun _ _ _ => h.deviceStage)

/-- The real run uses the holder's total DATE step in the same four-stage
sequence as the registered holder. -/
theorem registeredReal_eq_fourStages :
    registeredReal h = fourStages h.bbsWideStage
      (fun _ => dateWide h.dateCfg h.request.pedersen h.dateStatement h.dateCyclic h.dateOpening)
      (fun _ _ => h.pseudonymStage) (fun _ _ _ => h.deviceStage) := by
  funext cache
  simp only [registeredReal, fourAttempts, fourStages, StateT.run, registeredDateWide, bind_map_left]
  apply bind_congr
  rintro ⟨_ | b, c⟩
  · rfl
  · exact bind_congr fun ⟨_, _⟩ => rfl

/-- Sum of the four statistical losses when the presentation begins on an
empty mixed oracle cache. -/
noncomputable def registeredSimulationLoss : ℝ≥0∞ :=
  FourEntryHolderConfig.bbsFreshSimulationLoss U N +
    ((dateWideScalarBudget h.dateCfg : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ +
      (((2 * k : Nat) : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ + h.deviceSimulationLoss))

private theorem cover_empty {Device : Type} {slot : Fin 3} {cache : Cache Key (FieldWord × Device)}
    (fresh : ∀ text, cache (scalarKey slot text) = none) : CoversScalarSlot slot ∅ cache := by
  intro text hit
  simp [fresh text] at hit

/-- Four-entry privacy for the actual stage procedures, conditional on their
common public inputs. The simulated BBS, DATE and PM prefixes write to their
own DSTs, so the subsequent slot needs no prior-address loss. -/
theorem registeredReal_sim_tv (base : BbsVectorPrivacy.Nonzero BlsG1) (x : BLSScalar)
    (admitted : h.Admitted x) (hHT : h.deviceContext.HT ≠ 0)
    (hEntries : 0 < h.deviceContext.stmt.commitments.length * cfg.reps) :
    viewDistance ((registeredReal h).run (fun _ => none))
      (((registeredStagePublic h).sim base x).run (fun _ => none)) ≤ registeredSimulationLoss h := by
  let spec := registeredStagePublic h
  unfold registeredReal RegisteredStagePublic.sim registeredSimulationLoss
  refine fourAttempts_tv _ _ _ _ _ _ _ _ _ _ _ _ _
    (h.bbsWideStage_empty_stageSim_tv base x (fun _ => admitted.related)) ?_ ?_ ?_
  · intro b c₁ hb
    have cover : CoversScalarSlot 1 ∅ c₁ := cover_empty fun text =>
      spec.bbs.stageSim_preserves_other base x (fun _ => none) (scalarKey 1 text)
        (fun payload => scalarKey_ne_of_slot_ne (by decide : (1 : Fin 3) ≠ 0) text payload) hb
    have related := dateWitness_related h.dateCfg h.request.pedersen h.dateStatement
      h.dateCyclic h.dateOpening (h.issued.core.opens h.request.pedersen h.dateCfg.position)
      admitted.dateLower admitted.dateUpper
    have law := dateWide_sim_tv h.dateCfg h.request.pedersen h.dateStatement h.dateCyclic h.dateOpening
      related c₁ ∅ cover
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at law
    exact law
  · intro b c₁ hb d c₂ hd
    have cover : CoversScalarSlot 2 ∅ c₂ := cover_empty fun text => by
      have afterDate := dateSim_offSlot spec.dateCfg spec.bbs.request.pedersen spec.dateStatement
        spec.dateCyclic c₁ (scalarKey 2 text)
        (fun payload => scalarKey_ne_of_slot_ne (by decide : (2 : Fin 3) ≠ 1) text payload) hd
      have afterBbs := spec.bbs.stageSim_preserves_other base x (fun _ => none) (scalarKey 2 text)
        (fun payload => scalarKey_ne_of_slot_ne (by decide : (2 : Fin 3) ≠ 0) text payload) hb
      exact afterDate.trans afterBbs
    have law := pseudonymWide_sim_tv h.pseudonymCfg h.request.pedersen h.pseudonymStatement h.pseudonymOpenings
      admitted.pseudonym c₂ ∅ cover
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at law
    exact law
  · intro b c₁ hb d c₂ hd p c₃ hp
    have fresh (key : LogicalDeviceKey) : c₃ (.inr key) = none := by
      have afterPm := pseudonymSim_offSlot spec.pseudonymCfg spec.bbs.request.pedersen
        spec.pseudonymStatement c₂ (.inr key)
        (fun payload => (scalarKey_ne_device 2 payload key).symm) hp
      have afterDate := dateSim_offSlot spec.dateCfg spec.bbs.request.pedersen spec.dateStatement
        spec.dateCyclic c₁ (.inr key) (fun payload => (scalarKey_ne_device 1 payload key).symm) hd
      have afterBbs := spec.bbs.stageSim_preserves_other base x (fun _ => none) (.inr key)
        (fun payload => (scalarKey_ne_device 0 payload key).symm) hb
      exact afterPm.trans (afterDate.trans afterBbs)
    exact h.deviceStage_simDeviceStage_tv admitted.device hHT hEntries c₃ fresh

end DeviceBinding.AcceptedTranscript.G1

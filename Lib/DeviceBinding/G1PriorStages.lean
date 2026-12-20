-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1ScalarPriorStages
import DeviceBinding.G1DevicePriorPrivacy
import DeviceBinding.G1BbsPriorPrivacy
import DeviceBinding.G1PriorHistory

/-! # Four registered stages on a mixed cache with prior answers -/

namespace DeviceBinding.AcceptedTranscript.G1

open G2 CanonicalFourSlot Socket OracleComp OracleSpec ENNReal SharedBitFSPrivacy

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k Tom cfg)

/-- Each stage pays for hits against its own incoming address cover.
The device term includes collisions among the current candidate sets. -/
noncomputable def registeredPriorLoss (prior : PriorAddresses) : ℝ≥0∞ :=
  FourEntryHolderConfig.bbsPriorSimulationLoss U N prior.bbs.card +
    (((dateWideScalarBudget h.dateCfg : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ +
      (prior.date.card : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) +
      ((((2 * k : Nat) : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ +
        (prior.nym.card : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) +
        (rootLoss h.deviceContext prior.device.length + localSimulationLoss h.deviceContext.cap)))

variable [AddCommGroup Tom] [Module TomScalar Tom]

/-- Compare the real stages to the public simulator on the same initial
table. Each simulated prefix preserves the cover of the next slot.
The comparison includes the returned cache and all early aborts. -/
theorem registeredReal_prior_sim_tv (base : BbsVectorPrivacy.Nonzero BlsG1) (x : BLSScalar)
    (admitted : h.Admitted x) (hHT : h.deviceContext.HT ≠ 0)
    (hEntries : 0 < h.deviceContext.stmt.commitments.length * cfg.reps)
    (bound : L ≤ 128) (cache : h.Cache) (prior : PriorAddresses) (cover : prior.Covers cache) :
    viewDistance ((registeredReal h).run cache)
      (((registeredStagePublic h).sim base x).run cache) ≤ registeredPriorLoss h prior := by
  unfold registeredReal RegisteredStagePublic.sim registeredPriorLoss
  refine fourAttempts_tv _ _ _ _ _ _ _ _ _ _ _ _ _
    (h.bbsWideStage_prior_stageSim_tv base x (fun _ => admitted.related) bound cache prior.bbs cover.bbs)
    ?_ ?_ ?_
  · intro b c₁ hb
    have related := dateWitness_related h.dateCfg h.request.pedersen h.dateStatement
      h.dateCyclic h.dateOpening (h.issued.core.opens h.request.pedersen h.dateCfg.position)
      admitted.dateLower admitted.dateUpper
    exact dateWide_sim_tv h.dateCfg h.request.pedersen h.dateStatement h.dateCyclic h.dateOpening
      related c₁ prior.date (date_cover_after_bbs h base x cache prior.date cover.date b c₁ hb)
  · intro b c₁ hb d c₂ hd
    exact pseudonymWide_sim_tv h.pseudonymCfg h.request.pedersen h.pseudonymStatement h.pseudonymOpenings
      admitted.pseudonym c₂ prior.nym
      (pseudonym_cover_after_date h base x cache prior.nym cover.nym b c₁ hb d c₂ hd)
  · intro b c₁ hb d c₂ hd p c₃ hp
    exact h.deviceStage_simDeviceStage_prior_tv admitted.device hHT hEntries c₃ prior.device
      (device_cover_after_pseudonym h base x cache prior.device cover.device b c₁ hb d c₂ hd p c₃ hp)

/-- Every occupied cell is unchanged by the real execution. The statement
also holds on abort paths and requires no validity or size assumptions. -/
theorem registeredReal_preserves_prior (cache : h.Cache) {out : Option h.Output × h.Cache}
    (ho : out ∈ support ((registeredReal h).run cache)) : ExtendsTable cache out.2 := by
  intro key reply present
  change out ∈ support (h.bbsWideStage.run cache >>= _) at ho
  obtain ⟨⟨ob, c₁⟩, hb, rest⟩ := (mem_support_bind_iff _ _ _).mp ho
  have keptB : c₁ key = some reply := h.bbsWideStage_preserves cache hb key reply present
  cases ob
  · rw [support_pure, Set.mem_singleton_iff] at rest
    rw [rest]
    exact keptB
  change out ∈ support ((registeredDateWide h).run c₁ >>= _) at rest
  obtain ⟨⟨od, c₂⟩, hd, rest⟩ := (mem_support_bind_iff _ _ _).mp rest
  have keptD : c₂ key = some reply := registeredDateWide_preserves_prior h c₁ hd key reply keptB
  cases od
  · rw [support_pure, Set.mem_singleton_iff] at rest
    rw [rest]
    exact keptD
  change out ∈ support (h.pseudonymStage.run c₂ >>= _) at rest
  obtain ⟨⟨op, c₃⟩, hp, rest⟩ := (mem_support_bind_iff _ _ _).mp rest
  have keptP : c₃ key = some reply := pseudonymStage_preserves_prior h c₂ hp key reply keptD
  cases op
  · rw [support_pure, Set.mem_singleton_iff] at rest
    rw [rest]
    exact keptP
  change out ∈ support (h.deviceStage.run c₃ >>= _) at rest
  obtain ⟨⟨oe, c₄⟩, he, finish⟩ := (mem_support_bind_iff _ _ _).mp rest
  rw [support_pure, Set.mem_singleton_iff] at finish
  rw [finish]
  exact h.deviceStage_preserves_prior c₃ he key reply keptP

end DeviceBinding.AcceptedTranscript.G1

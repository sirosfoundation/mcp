-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliarySelectedAnchors

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Socket CanonicalFourSlot AuxiliaryTrials

private theorem chosen_pa {n m bits : Nat} {p : Profile} (a b : ChallengeWords p n m bits)
    (field : Option (PARoles p) → ChallengeWords p n m bits) (i : SMRound) (bit : a.smBit i ≠ b.smBit i)
    (separate : ∀ j, p = .separatePA → paChallenge a (scheduledRound p j) ≠ paChallenge (field (some j)) (scheduledRound p j)) :
    paChallenge a i ≠ paChallenge b i ∨ paChallenge a i ≠ paChallenge (field (paChoice p i)) i := by
  cases p with
  | sharedBit =>
    left
    cases ea : a.smBit i <;> cases eb : b.smBit i <;> simp_all [paChallenge]
  | separatePA => exact Or.inr (separate i rfl)

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

def enrolledOpenings (a : Obs) (Q : P256Point) (core : DeviceOpenings) : Prop :=
  let stmt := (v.codec.nativeStatement (v.device.statement a.output) cfg.bx).val
  ∃ e : DeviceEnrollment stmt.limbBits Q, List.Forall₂ (Opens pg) stmt.commitments core ∧
    core.map (fun op => op.1.val) = e.issuedLimbs

/-- All indices and auxiliary witnesses below are taken from the finite chosen
schedule. The signature candidate uses only the two physical responses. -/
def selectedRecovery (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (a : SelectedViews Obs limbs (PARoles profile)) (Q : P256Point) (core : DeviceOpenings) : Prop :=
  ∃ i : SMRound, ∃ diff,
    observedRecovery (profile := profile) pg v outside GT HT valid a.original a.physical (a.field none)
      (a.field (paChoice profile i)) a.transfer i Q core diff

/-- A kept record of the registered experiment, with authentic openings of the
enrolled key limbs, supplies a physical signature candidate, an explicit local
commitment conflict, or a SHA collision at two selected original-table inputs. -/
theorem enrolled_schedule_recovers (indexFits : limbs*cfg.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (log : SigningLog)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    {T U : Nat} (z : SearchRecord Obs limbs cfg.reps T U)
    (sampled : z ∈ support (registeredSearch (profile := profile) pg v outside secret outsideShake parsed wallet log T U)) :
    let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
    let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    let rounds := scheduledRound profile
    let a := selectedViews fits outside rounds score (fun o => o.binding) z
    (∀ o : Obs × SigningLog, score o = true →
      ∃ s n hn, innerMessage pg v o.1.output = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) →
    changedGood (fun o : Obs × SigningLog => o.1.binding) (fun _ => score) (recordPair z) = true →
    ¬searchMiss fits outside rounds z.2.1.1 (fun p => score p.1.1) (fun p => p.1.1.1.binding) z.2.1.2 z.2.2 →
    ∀ Q core, enrolledOpenings pg v a.original Q core →
      selectedRecovery pg v outside GT HT valid a Q core ∨ selectedCollision pg v rounds (sha outside z.2.1.2) parsed a := by
  intro fits score rounds a framed changed found Q core enrolled
  rcases selected_views_anchor (profile := profile) pg v rounds indexFits outside secret outsideShake parsed wallet log
    GT HT valid k schemaWidth nonce z sampled framed changed found with anchors | coll
  · obtain ⟨hb,ht,hf⟩ := anchors
    obtain ⟨⟨ca,cb,ct,cf⟩,diff,link,sep,i,bit⟩ := selected_views_verify (profile := profile) pg v rounds indexFits
      outside secret outsideShake parsed wallet log GT HT valid k schemaWidth nonce z sampled framed changed found
    obtain ⟨enrollment,opened,values⟩ := enrolled
    let word := fun o : Obs => (observationAnswer profile valid o).2
    have pa := chosen_pa (word a.original) (word a.physical) (fun r => word (a.field r)) i bit sep
    exact Or.inl ⟨i,diff,aligned_observations_recover (profile := profile) pg v outside GT HT valid a.original
      a.physical (a.field none) (a.field (paChoice profile i)) a.transfer i Q core ca hb cb
      (fun j => ⟨ht j,ct j⟩) (hf none) (cf none) (hf _) (cf _) diff link bit pa enrollment opened values⟩
  · exact Or.inr coll

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

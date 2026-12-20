-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryPartnerTests
import DeviceBinding.AuxiliaryRegisteredReadback

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd AuxiliaryTrials

def projectedWords {limbs reps : Nat} (profile : Profile) (bits : Nat) (fits : bits ≤ 256)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (root : BindingDigest) :=
  (projectDeviceTuple profile limbs reps bits (fits.trans (by decide)) (root,fixedVerifierWords table shake profile limbs reps root)).2

theorem transfer_projection {limbs reps bits : Nat} (profile : Profile) (fits : bits ≤ 256)
    (indexFits : limbs*reps ≤ 65536) (outside : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (w : World limbs reps) (d : BindingDigest) (j : Fin limbs) :
    (projectedWords (reps := reps) profile bits fits (sha outside w) shake d).transfer j =
      limbChallenge bits fits (w.1 (d,j)) := by
  funext t
  change ((splitRawWord bits (fits.trans (by decide)) (prefixWord (by decide : 256 ≤ 384)
    (sha outside w (transferAddress d j t)))).1) = _
  rw [sha, AuxiliaryTransfer.joined_transfer indexFits]
  rfl

/-- A returned transfer candidate supplies a scored partner at the same
digest and an actual distinct transfer challenge in at least one
repetition of this signed limb. Both sides use the shared raw SHA
function for the corresponding public table and its concrete projection. -/
theorem transfer_partner_witness {A : Type} {limbs reps bits T : Nat}
    (profile : Profile) (fits : bits ≤ 256) (indexFits : limbs*reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (F : World limbs reps → A) (score : A → Bool) (root : A → BindingDigest)
    (w : World limbs reps) (j : Fin limbs) (xs : Fin T → TransferBlock reps) (word : TransferBlock reps)
    (found : firstPassing (transferTest fits F score root w j) xs = some word) :
    let d := root (F w)
    let w' : World limbs reps := (Function.update w.1 (d,j) word,w.2)
    score (F w') = true ∧ root (F w') = d ∧
      ∃ t, (projectedWords (reps := reps) profile bits fits (sha outside w) shake d).transfer j t ≠
        (projectedWords (reps := reps) profile bits fits (sha outside w') shake (root (F w'))).transfer j t := by
  intro d w'
  have test := firstPassing_sound _ _ _ found
  simp only [transferTest,partnerTest,Bool.and_eq_true,decide_eq_true_eq,Prod.mk.injEq,and_true] at test
  obtain ⟨⟨⟨_,accept⟩,same⟩,changed⟩ := test
  refine ⟨accept,same,?_⟩
  rw [same,transfer_projection profile fits indexFits,transfer_projection profile fits indexFits]
  change ∃ t, limbChallenge bits fits (w.1 (d,j)) t ≠
    limbChallenge bits fits ((Function.update w.1 (d,j) word) (d,j)) t
  rw [Function.update_self]
  by_contra! h
  exact changed (funext fun i => (h i).symm)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

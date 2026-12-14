-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicFourSelection


namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal Star
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000


structure DeviceConfig where
  shake : PublicShake
  profile : Profile
  limbs : ℕ
  reps : ℕ
  bits : ℕ
  fits : bits ≤ 384

def reply (cfg : DeviceConfig) (H : PublicSHA) (k : LogicalDeviceKey) :=
  (fixedDeviceAnswer H cfg.shake cfg.profile cfg.limbs cfg.reps cfg.bits cfg.fits k).2

def substitute (H : PublicSHA) (k : LogicalDeviceKey) (w : BindingDigest) : PublicSHA :=
  Function.update H (preimage H k) w

def goodRoot (cfg : DeviceConfig) (H : PublicSHA) (k : LogicalDeviceKey) (w : BindingDigest) : Bool :=
  decide (Compatible (reply cfg H k) (reply cfg (substitute H k w) k))

def badRoots (cfg : DeviceConfig) (H : PublicSHA) (k : LogicalDeviceKey) : ℕ :=
  (Finset.univ.filter fun w => goodRoot cfg H k w = false).card

/-- An accounting predicate only. The extractor runs identically at
all cutoffs, and a large fibre is charged separately. -/
def clipped (cfg : DeviceConfig) (cut : ℕ) (H : PublicSHA) (k : LogicalDeviceKey)
    (old w : BindingDigest) : Bool :=
  if badRoots cfg H k ≤ cut then goodRoot cfg H k w else decide (w ≠ old)

theorem clipped_bound (cfg : DeviceConfig) (cut : ℕ) (H : PublicSHA)
    (k : LogicalDeviceKey) (old : BindingDigest) (atOld : H (preimage H k) = old) :
    clipped cfg cut H k old old = false ∧
    (Finset.univ.filter fun w => clipped cfg cut H k old w = false).card ≤ max bbsFiberBound cut := by
  by_cases small : badRoots cfg H k ≤ cut
  · have eq : substitute H k old = H := by unfold substitute; rw [← atOld,Function.update_eq_self]
    simp only [clipped, small,ite_true]
    refine ⟨?_,small.trans (le_max_right _ _)⟩
    simp [goodRoot,eq,compatible_irrefl]
  · have one : 1 ≤ bbsFiberBound := Nat.le_add_left _ _
    have bound := one.trans (le_max_left bbsFiberBound cut)
    simp only [clipped, small, ite_false, ne_eq, not_true_eq_false,decide_false,
      decide_eq_false_iff_not,not_not, true_and]
    refine le_trans ?_ bound
    exact Finset.card_le_one.mpr (fun x hx y hy =>
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

variable {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
  (outside : PublicSHA) (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)
  (s : Selection C outside dev) (P : OracleComp RawSHA A) (score : A → Bool)
  (cfg : DeviceConfig) (cut : ℕ)

def comparison (c : Words n) : Fin 4 → BindingDigest → BindingDigest → Bool :=
  let H := sha C number outside c
  let a := run P H
  Fin.snoc (fun i _ w => decide (viewAt (changeFirst H i (msg a i) w) i (msg a i) ≠ viewAt H i (msg a i)))
    (clipped cfg cut H (dev a).key)

theorem comparison_bound (c : Words n) (i : Fin 4) :
    let a := run (simulateQ (route C number outside) P) c
    let j := pick C number outside msg dev s a i
    comparison C number outside msg dev P cfg cut c i (c j) (c j) = false ∧
      (Finset.univ.filter fun w => comparison C number outside msg dev P cfg cut c i (c j) w = false).card ≤
        max bbsFiberBound cut := by
  rw [exactRun]
  let H := sha C number outside c
  let a := run P H
  have selected (i : Fin 4) : H (address C number (pick C number outside msg dev s a i)) =
      c (pick C number outside msg dev s a i) := at_address _ _ _ _ _
  cases i using Fin.lastCases with
  | last =>
    simp only [comparison,Fin.snoc_last]
    apply clipped_bound
    have e := selected (Fin.last 3)
    rw [device_address C number outside msg dev s a c] at e
    exact e
  | cast i =>
    simp only [comparison,Fin.snoc_castSucc]
    have e := selected i.castSucc
    rw [scalar_address C number outside msg dev s a i c] at e
    have self : changeFirst H i (msg a i) (c (pick C number outside msg dev s a i.castSucc)) = H := by
      unfold changeFirst
      rw [← e]
      exact Function.update_eq_self ..
    constructor
    · change decide (viewAt (changeFirst H i (msg a i) _) i (msg a i) ≠ viewAt H i (msg a i)) = false
      rw [self]
      simp
    · refine le_trans ?_ ((scalarReplay_fiber H i (msg a i) (viewAt H i (msg a i))).trans (le_max_left _ _))
      apply Finset.card_le_card
      intro w hit
      have same := (Finset.mem_filter.mp hit).2
      simp only [decide_eq_false_iff_not,ne_eq,not_not] at same
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, same⟩

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour

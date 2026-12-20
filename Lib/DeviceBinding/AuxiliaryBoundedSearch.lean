-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryPartnerTests

/-! Independent candidate words within each search suffice. All transfer
limbs may share the same candidate vector; the link and all PA rounds may
share their own vector. No independence of success across roles is used. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd AuxiliaryTrials

noncomputable def searchTail (population threshold trials : Nat) : ENNReal :=
  ((population - (threshold+1))^trials : Nat) / (population^trials : ENNReal)

private theorem firstPassing_miss {W : Type} [Fintype W] [DecidableEq W] [SampleableType W]
    (test : W → Bool) (h T : Nat) (many : h < (Finset.univ.filter fun w => test w = true).card) :
    Pr{let xs ← $ᵗ (Fin T → W)}[firstPassing test xs = none] ≤ searchTail (Fintype.card W) h T := by
  classical
  rw [SampleableType.prEvent_uniformSample, count_misses, Fintype.card_fun, Fintype.card_fin]
  unfold searchTail
  push_cast
  apply ENNReal.div_le_div_right
  exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le_sub_left many _) T

abbrev SearchCoins (reps T U : Nat) := (Fin T → TransferBlock reps) × (Fin U → BindingDigest)

def fieldTest {A R : Type} {limbs reps : Nat} (outside : ByteArray → BindingDigest)
    (rounds : R → SMRound) (F : World limbs reps → A) (score : A → Bool)
    (root : A → BindingDigest) (w : World limbs reps) : Option R → BindingDigest → Bool
  | none => linkTest outside F score root w
  | some i => paTest outside F score root w (rounds i)

/-- Failing to find a valid word in any of the prescribed bounded searches. -/
def searchMiss {A R : Type} {limbs reps bits T U : Nat} (fits : bits ≤ 256)
    (outside : ByteArray → BindingDigest) (rounds : R → SMRound) (F : World limbs reps → A)
    (score : A → Bool) (root : A → BindingDigest) (w : World limbs reps) (xs : SearchCoins reps T U) : Prop :=
  (∃ j, firstPassing (transferTest fits F score root w j) xs.1 = none) ∨
    ∃ i, firstPassing (fieldTest outside rounds F score root w i) xs.2 = none

theorem regular_search_miss {A R : Type} [Fintype R] {limbs reps bits : Nat}
    (fits : bits ≤ 256) (outside : ByteArray → BindingDigest) (rounds : R → SMRound)
    (F : World limbs reps → A) (score : A → Bool) (root : A → BindingDigest)
    (w : World limbs reps) (ht hx T U : Nat) (accepted : score (F w) = true)
    (regular : w ∉ rareWorlds fits outside rounds F score root ht hx) :
    Pr{let xs ← $ᵗ SearchCoins reps T U}[searchMiss fits outside rounds F score root w xs] ≤
      limbs * searchTail (Fintype.card (TransferBlock reps)) ht T +
      (1+Fintype.card R : Nat) * searchTail (Fintype.card BindingDigest) hx U := by
  classical
  obtain ⟨tr,li,pa⟩ := regular_test_counts fits outside rounds F score root w ht hx accepted regular
  unfold searchMiss
  apply (prEvent_or_le _ _ _).trans
  apply add_le_add
  · apply SampleableType.prEvent_uniformSample_prod_le_of_forall_snd
    intro _
    simpa only [Fintype.card_fin] using prEvent_exists_le_card_mul _ _
      (fun j => firstPassing_miss (transferTest fits F score root w j) ht T (tr j))
  · apply SampleableType.prEvent_uniformSample_prod_le_of_forall_fst
    intro _
    have members (i : Option R) : hx < (Finset.univ.filter fun v =>
        fieldTest outside rounds F score root w i v = true).card := by
      cases i with
      | none => exact li
      | some i => exact pa i
    simpa only [Fintype.card_option, Nat.add_comm 1] using prEvent_exists_le_card_mul _ _
      (fun i => firstPassing_miss (fieldTest outside rounds F score root w i) hx U (members i))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

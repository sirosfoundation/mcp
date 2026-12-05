-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryPhysicalAvailability
import DeviceBinding.AuxiliaryReplayTrials

/-! A candidate can be tested by evaluating the client on one changed
table. No enumeration of accepting tables is part of the test. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd

/-- After computing the original address, test a replacement word by
running the client once on the changed table, rescoring its output,
checking its address, and comparing the projected challenges. -/
def partnerTest {K W A V : Type} [DecidableEq K] [DecidableEq W] [DecidableEq V]
    (out : (K → W) → A) (score : A → Bool) (address : A → K) (project : K → W → V)
    (c : K → W) (w : W) : Bool :=
  let k := address (out c)
  let result := out (Function.update c k w)
  decide (w ≠ c k) && score result && decide (address result = k) &&
    decide (project k w ≠ project k (c k))

private theorem test_words {K W A V : Type} [Fintype K] [Fintype W]
    [DecidableEq K] [DecidableEq W] [DecidableEq V]
    (out : (K → W) → A) (score : A → Bool) (address : A → K) (project : K → W → V) (c : K → W) :
    let acc := Finset.univ.filter fun t => score (out t) = true
    let pick := fun t => address (out t)
    (Finset.univ.filter fun w => partnerTest out score address project c w = true) =
      usable acc pick (fun t w => project (pick t) w ≠ project (pick t) (t (pick t))) c := by
  ext w
  simp [partnerTest, mem_usable, alternatives, and_assoc]

def transferTest {A : Type} {limbs reps bits : Nat} (fits : bits ≤ 256)
    (F : World limbs reps → A) (score : A → Bool) (root : A → BindingDigest)
    (world : World limbs reps) (j : Fin limbs) : TransferBlock reps → Bool :=
  partnerTest (fun b => F (b,world.2)) score (fun a => (root a,j))
    (fun _ => limbChallenge bits fits) world.1

def xmdTest {A : Type} (outside : ByteArray → BindingDigest) (dst : ByteArray)
    (out : SeedTable → A) (score : A → Bool) (msg : A → ByteArray) (c : SeedTable) :
    BindingDigest → Bool :=
  partnerTest out score (fun a => outside (b0Key (msg a) dst)) (fun k w =>
    fieldChallenge (toFieldWord (output w (outside (blockKey (k.val ^^^ w.val) 2 dst))))) c

theorem transfer_sparse_iff {A : Type} {limbs reps bits : Nat} (fits : bits ≤ 256)
    (F : World limbs reps → A) (score : A → Bool) (root : A → BindingDigest)
    (w : World limbs reps) (j : Fin limbs) (h : Nat) :
    w.1 ∈ transferRare fits F score root w.2.1 w.2.2 j h ↔
      score (F w) = true ∧ (Finset.univ.filter (fun v => transferTest fits F score root w j v = true)).card ≤ h := by
  unfold transferRare transferTest
  rw [test_words]
  simp

theorem xmd_sparse_iff {A : Type} (outside : ByteArray → BindingDigest) (dst : ByteArray)
    (out : SeedTable → A) (score : A → Bool) (msg : A → ByteArray) (c : SeedTable) (h : Nat) :
    c ∈ rareTables outside dst out score msg h ↔
      score (out c) = true ∧ (Finset.univ.filter (fun v => xmdTest outside dst out score msg c v = true)).card ≤ h := by
  unfold rareTables xmdTest
  rw [test_words]
  simp

def linkTest {A : Type} {limbs reps : Nat} (outside : ByteArray → BindingDigest)
    (F : World limbs reps → A) (score : A → Bool) (root : A → BindingDigest)
    (w : World limbs reps) : BindingDigest → Bool :=
  xmdTest (AuxiliaryTransfer.joined (joinFirst outside (deviceFieldDST 2) w.2.2) w.1) (deviceFieldDST 1)
    (fun l => F (w.1,l,w.2.2)) score (fun a => roleInput none (root a)) w.2.1

def paTest {A : Type} {limbs reps : Nat} (outside : ByteArray → BindingDigest)
    (F : World limbs reps → A) (score : A → Bool) (root : A → BindingDigest)
    (w : World limbs reps) (i : SMRound) : BindingDigest → Bool :=
  xmdTest (AuxiliaryTransfer.joined (joinFirst outside (deviceFieldDST 1) w.2.1) w.1) (deviceFieldDST 2)
    (fun p => F (w.1,w.2.1,p)) score (fun a => roleInput (some i) (root a)) w.2.2

set_option maxRecDepth 4000 in
/-- At every scoring original outside the scarce event, the actual
candidate predicates each accept more than the chosen threshold. -/
theorem regular_test_counts {A R : Type} [Fintype R] {limbs reps bits : Nat}
    (fits : bits ≤ 256) (outside : ByteArray → BindingDigest) (rounds : R → SMRound)
    (F : World limbs reps → A) (score : A → Bool) (root : A → BindingDigest)
    (w : World limbs reps) (ht hx : Nat) (accepted : score (F w) = true)
    (regular : w ∉ rareWorlds fits outside rounds F score root ht hx) :
    (∀ j, ht < (Finset.univ.filter fun v => transferTest fits F score root w j v = true).card) ∧
    hx < (Finset.univ.filter fun v => linkTest outside F score root w v = true).card ∧
    ∀ i, hx < (Finset.univ.filter fun v => paTest outside F score root w (rounds i) v = true).card := by
  classical
  rcases w with ⟨b,l,p⟩
  simp only [rareWorlds, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, not_or, not_exists] at regular
  refine ⟨fun j => ?_, ?_, fun i => ?_⟩
  · have no := regular.1.1 j
    have eq := transfer_sparse_iff fits F score root (b,l,p) j ht
    dsimp only at eq
    rw [eq, and_iff_right accepted] at no
    exact Nat.lt_of_not_ge no
  · have no := regular.1.2
    unfold linkRare at no
    rw [xmd_sparse_iff, and_iff_right accepted] at no
    exact Nat.lt_of_not_ge no
  · have no := regular.2 i
    unfold paRare at no
    rw [xmd_sparse_iff, and_iff_right accepted] at no
    exact Nat.lt_of_not_ge no

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryReplayAvailability
import DeviceBinding.SharedShaXmd

/-! A local XMD partner can change just the first output block. The second
block is still evaluated on its actual dependent input on the same public
SHA table. A field-challenge fiber is small for every such continuation. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryXmd
open SharedShaXmd

set_option exponentiation.threshold 512

/-- Raw SHA input used for the first output block of the Annex expansion. -/
def firstAddress (sha : ByteArray → BindingDigest) (msg dst : ByteArray) :=
  blockKey (sha (b0Key msg dst)).val 1 dst

/-- Updating the first reply keeps the seed and evaluates block two at its
new XOR-derived bytes under the original table. -/
theorem first_update (sha : ByteArray → BindingDigest) (msg dst : ByteArray) (w : BindingDigest) :
    fixedExpand (Function.update sha (firstAddress sha msg dst) w) msg dst =
      output w (sha (blockKey ((sha (b0Key msg dst)).val ^^^ w.val) 2 dst)) := by
  have different := b0Key_ne_blockKey msg dst (sha (b0Key msg dst)).val 1
  unfold fixedExpand firstAddress
  dsimp only
  simp only [Function.update_of_ne different, Function.update_self, Function.update_of_ne (blockKeys_round_ne _ _ _ _).symm]

/-- The ceiling of 2^384/p. Each field value has at most this many
representatives in the 384-bit output space. -/
def fieldFiberBound : Nat := (2^384 - 1) / coordinatePrime + 1

/-- The suffix can depend arbitrarily on the chosen first block. The class
bound counts at most one first block per integer representative. -/
theorem first_field_fiber (second : BindingDigest → BindingDigest) (target : Nat) :
    (Finset.univ.filter fun w => fieldChallenge (toFieldWord (output w (second w))) = target).card ≤
      fieldFiberBound := by
  classical
  let value := fun w => toFieldWord (output w (second w))
  let quotient := fun (w : BindingDigest) => (⟨(value w).val / coordinatePrime, by
    have le : (value w).val ≤ 2^384-1 := Nat.le_pred_of_lt (value w).isLt
    exact Nat.lt_succ_of_le (Nat.div_le_div_right le)⟩ : Fin fieldFiberBound)
  rw [← show (Finset.univ : Finset (Fin fieldFiberBound)).card = fieldFiberBound by simp]
  apply Finset.card_le_card_of_injOn quotient (fun _ _ => Finset.mem_univ _)
  intro w hw v hv eq
  have rem := (Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hv).2.symm
  change (value w).val % coordinatePrime = (value v).val % coordinatePrime at rem
  have quo := congrArg Fin.val eq
  change (value w).val / coordinatePrime = (value v).val / coordinatePrime at quo
  have whole : value w = value v := by
    apply Fin.ext
    calc
      _ = (value w).val % coordinatePrime + coordinatePrime * ((value w).val / coordinatePrime) :=
        (Nat.mod_add_div _ _).symm
      _ = _ := by rw [rem, quo]
      _ = _ := Nat.mod_add_div _ _
  have both := toFieldWord.injective whole
  exact congrArg Prod.fst both

/-- No independence of the second SHA output is needed for this actual
fixed-table experiment. Divide by 2^256 for a uniform replacement digest. -/
theorem updated_field_fiber (sha : ByteArray → BindingDigest) (msg dst : ByteArray) (target : Nat) :
    (Finset.univ.filter fun w => fieldChallenge (toFieldWord
      (fixedExpand (Function.update sha (firstAddress sha msg dst) w) msg dst)) = target).card ≤ fieldFiberBound := by
  simpa only [first_update] using first_field_fiber
    (fun w : BindingDigest => sha (blockKey ((sha (b0Key msg dst)).val ^^^ w.val) 2 dst)) target

open OracleSpec OracleComp ShakeFork.Counting

/-- Use the fiber bound on adaptive first-block lines. The second raw block
may be any function of the line and replacement word. A partner is required
to remain accepting and return to the same selected first-block address. -/
theorem first_block_rare {K A : Type} [Fintype K] [DecidableEq K]
    (P : OracleComp (K →ₒ BindingDigest) A) (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q)
    (acc : Finset (Table K BindingDigest)) (pick : Table K BindingDigest → K)
    (selected : ∀ c ∈ acc, pick c ∈ visitSet P c)
    (second : Table K BindingDigest → BindingDigest → BindingDigest) (h : Nat) :
    let field := fun c w => fieldChallenge (toFieldWord (output w (second c w)))
    let rare := acc.filter fun c => (usable acc pick (fun x w => field x w ≠ field x (x (pick x))) c).card ≤ h
    Fintype.card BindingDigest * rare.card ≤ Fintype.card (Table K BindingDigest) * q * (fieldFiberBound+h) :=
  projected_auxiliary_centers P q budget 0 acc pick selected
    (fun c w => fieldChallenge (toFieldWord (output w (second c w)))) _ h
    (fun c _ => first_field_fiber (second c) _)

end DeviceBinding.SharedShaReplay.AuxiliaryXmd

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedTranscript
import Mathlib.FieldTheory.Finite.Basic

namespace DeviceBinding.AcceptedTranscript

/-- The finite 33-octet A.7.2.3 word carries x and the parity of y. -/
def frameSec1Finite (x y : Nat) : ByteArray :=
  bytes (UInt8.ofNat (2 + y % 2) :: frameUint 32 x)

theorem sec1Tag_toNat (y : Nat) : (UInt8.ofNat (2 + y % 2)).toNat = 2 + y % 2 := by
  apply UInt8.toNat_ofNat_of_lt'
  change 2 + y % 2 < 256
  omega

theorem sec1Tag_valid (y : Nat) : UInt8.ofNat (2 + y % 2) = 2 ∨ UInt8.ofNat (2 + y % 2) = 3 := by
  have h : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem sec1Tag_ne_zero (y : Nat) : UInt8.ofNat (2 + y % 2) ≠ 0 := by
  rcases sec1Tag_valid y with h | h <;> rw [h] <;> decide

/-- In a prime field with modulus 3 mod 4, the A.7.2.3 quarter-power
    root check and parity selection recover the original square root. -/
theorem sec1RootOfSquare {p : Nat} [Fact p.Prime] (hp : p % 4 = 3) (y : ZMod p) :
    let root := Nat.powMod (y ^ 2).val ((p + 1) / 4) p
    root * root % p = (y ^ 2).val ∧
      (if root % 2 = y.val % 2 then root else p - root) = y.val := by
  let exponent := (p + 1) / 4
  let root := Nat.powMod (y ^ 2).val exponent p
  have hpPos : 0 < p := (Fact.out : p.Prime).pos
  have hExponent : 2 * exponent * 2 = (p - 1) + 2 := by
    dsimp only [exponent]
    omega
  have hRootLt : root < p := by
    dsimp only [root]
    rw [Nat.powMod_def]
    exact Nat.mod_lt _ hpPos
  have hRootCast : (root : ZMod p) = (y ^ 2) ^ exponent := by
    dsimp only [root]
    rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]
  have hSquare : (root : ZMod p) ^ 2 = y ^ 2 := by
    rw [hRootCast]
    simp only [← pow_mul, hExponent, pow_add]
    by_cases h : y = 0
    · simp [h]
    · rw [ZMod.pow_card_sub_one_eq_one h, one_mul]
  have hRootVal := ZMod.val_natCast_of_lt hRootLt
  constructor
  · have h := congrArg ZMod.val hSquare
    rwa [pow_two (root : ZMod p), ZMod.val_mul, hRootVal] at h
  · change (if root % 2 = y.val % 2 then root else p - root) = y.val
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSquare with h | h
    · have hValue := congrArg ZMod.val h
      rw [hRootVal] at hValue
      simp only [hValue, ite_true]
    · by_cases hy : y = 0
      · have hValue := congrArg ZMod.val h
        rw [hy, neg_zero, hRootVal] at hValue
        simp only [hValue, hy, ite_true]
      · let _ : NeZero y := ⟨hy⟩
        have hValue := congrArg ZMod.val h
        rw [hRootVal, ZMod.val_neg_of_ne_zero y] at hValue
        have hyLt := y.val_lt
        have hParity : root % 2 ≠ y.val % 2 := by omega
        rw [ite_eq_right hParity]
        omega

/-- Integer residue equality is sufficient to construct the corresponding
    finite point over the prime field. -/
theorem sec1Equation_of_residue {p x y b : Nat}
    (h : ((y : Int) ^ 2) % (p : Int) = ((x : Int) ^ 3 - 3 * x + b) % (p : Int)) :
    (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 - 3 * x + b := by
  simpa only [ZMod.intCast_mod, Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat] using congrArg (fun z : Int => (z : ZMod p)) h

end DeviceBinding.AcceptedTranscript

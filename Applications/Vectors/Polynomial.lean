-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ThreeLayouts

/-! A scalar reference for two polynomial coefficients. Neither scalar
encoding nor multiplication by the scope point is part of this test. -/

namespace Applications.Vectors
open DeviceBinding Star
set_option exponentiation.threshold 1024
set_option autoImplicit false

def linear (a b z : Nat) : Nat := (a + b * z) % blsOrder

theorem scalar (a b z : Nat) :
    linear a b z =
      (Pseudonym.polynomialValue (z : BLSScalar) ![(a : BLSScalar),(b : BLSScalar)]).val := by
  rw [Pseudonym.polynomialValue,Fin.sum_univ_two]
  change linear a b z = ((a : BLSScalar) * (z : BLSScalar) ^ 0 + b * (z : BLSScalar) ^ 1).val
  rw [pow_zero,mul_one,pow_one,← Nat.cast_mul,← Nat.cast_add]
  exact (ZMod.val_natCast _ _).symm

/-- Reversing the same two positive values changes this evaluation. -/
theorem order_matters : linear 5 7 11 = 82 ∧ linear 7 5 11 = 62 := by decide

theorem wrap : linear (blsOrder - 1) 3 2 = 5 := by decide

theorem boundary : linear 9 2 0 = 9 ∧ linear (blsOrder - 1) 1 1 = 0 := by decide

end Applications.Vectors

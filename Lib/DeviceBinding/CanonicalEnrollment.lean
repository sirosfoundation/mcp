-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalSigningTarget
import DeviceBinding.P256Order

/-! # Constructing the registered limbs of a nonidentity P-256 point

The registration record used by authentication exists for every honest public
key at each admitted limb width. Its values are fixed by the public point.
-/

namespace DeviceBinding

set_option maxRecDepth 3500

private def coordinateLimbs (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, x => x % (2 ^ width) :: coordinateLimbs width count (x / (2 ^ width))

private theorem coordinateLimbs_length (width count x : Nat) :
    (coordinateLimbs width count x).length = count := by
  induction count generalizing x with
  | zero => rfl
  | succ k ih => simp [coordinateLimbs, ih]

private theorem coordinateLimbs_bounded (width count x : Nat) :
    ∀ a ∈ coordinateLimbs width count x, a < 2 ^ width := by
  induction count generalizing x with
  | zero => simp [coordinateLimbs]
  | succ k ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.mod_lt _ (by positivity)
    · exact ih _ _ ha

private theorem from_coordinateLimbs (width count x : Nat) (hx : x < (2 ^ width) ^ count) :
    fromLimbs width (coordinateLimbs width count x) = x := by
  induction count generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    rfl
  | succ k ih =>
    change x % (2 ^ width) + (2 ^ width) * fromLimbs width (coordinateLimbs width k (x / 2 ^ width)) = x
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa only [pow_succ] using hx))]
    exact Nat.mod_add_div ..

/-- The issued little-endian coordinates of an honest public key at a profile width. -/
def canonicalDeviceEnrollment (width : Nat) (hw : width = 64 ∨ width = 96 ∨ width = 128)
    (Q : P256Point) (hQ : Q ≠ 0) : DeviceEnrollment width Q := by
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y hcurve =>
    let k := (256 + width - 1) / width
    let xs := coordinateLimbs width k x.val
    let ys := coordinateLimbs width k y.val
    have hk : tomOrder ≤ (2 ^ width) ^ k := by
      rcases hw with rfl | rfl | rfl <;> decide
    have hx : fromLimbs width xs = x.val := from_coordinateLimbs width k x.val (x.val_lt.trans_le hk)
    have hy : fromLimbs width ys = y.val := from_coordinateLimbs width k y.val (y.val_lt.trans_le hk)
    have hlen : xs.length = k := coordinateLimbs_length ..
    have hxy : keyXY width (xs ++ ys) = (x.val, y.val) := by
      change (fromLimbs width ((xs ++ ys).take k), fromLimbs width ((xs ++ ys).drop k)) = _
      rw [← hlen, List.take_left, List.drop_left, hx, hy]
    refine ⟨xs ++ ys, ?_, ?_⟩
    · refine ⟨hw, ?_, ?_, ?_, ?_, ?_⟩
      · change (xs ++ ys).length = 2 * k
        rw [List.length_append, hlen, show ys.length = k from coordinateLimbs_length ..]
        omega
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha <;> exact coordinateLimbs_bounded _ _ _ a ha
      · exact hxy ▸ x.val_lt
      · exact hxy ▸ y.val_lt
      · rw [hxy]
        apply (ZMod.natCast_eq_natCast_iff _ _ tomOrder).mp
        simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
        have h := (p256Curve.equation_iff x y).mp hcurve.1
        change y^2 + 0*x*y + 0*y = x^3 + 0*x^2 + (-3)*x + p256B at h
        simp only [zero_mul, add_zero, neg_mul] at h
        change y^2 + 3*x = x^3 + p256B
        linear_combination h
    · change some (x.val, y.val) = some (keyXY width (xs ++ ys))
      rw [hxy]

/-- All public keys in the nonzero-secret P-256 game admit this public enrollment. -/
def signingKeyEnrollment (width : Nat) (hw : width = 64 ∨ width = 96 ∨ width = 128)
    (d : {s : P256Scalar // s ≠ 0}) :
    let _ := p256ScalarModule p256_order_annihilates
    DeviceEnrollment width (d.val • p256Generator) := by
  let _ := p256ScalarModule p256_order_annihilates
  exact canonicalDeviceEnrollment width hw _ (smul_ne_zero d.property p256Generator_ne_zero)

end DeviceBinding

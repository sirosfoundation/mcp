-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.P256Order
import DeviceBinding.SigningLatePoint

/-! # Usable randomized ECDSA nonces on P-256

A fixed reduced x-coordinate has at most two unreduced x-coordinates in the
base field, and each has at most two signs. For nonzero secret keys, excluding
zero nonces and the two bad reduced x-coordinates removes at most nine scalars.
-/

namespace DeviceBinding

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private theorem equal_x_by_residue {x y : Nat} (hx : x < tomOrder) (hy : y < tomOrder)
    (hr : x % p256Order = y % p256Order) (high : (p256Order ≤ x ↔ p256Order ≤ y)) : x = y := by
  have hLim : tomOrder < p256Order + p256Order := by decide
  by_cases h : p256Order ≤ x
  · have hyh := high.mp h
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : x-p256Order < p256Order),
      Nat.mod_eq_sub_mod hyh, Nat.mod_eq_of_lt (by omega : y-p256Order < p256Order)] at hr
    omega
  · rw [Nat.mod_eq_of_lt (by omega : x < p256Order), Nat.mod_eq_of_lt (by omega : y < p256Order)] at hr
    exact hr

private def nonceTag (u : P256Scalar) : Bool × Bool :=
  match p256Compress (u • p256Generator) with
  | none => (false,false)
  | some (x,sign) => (decide (p256Order ≤ x.val),sign)

/-- The nonzero P-256 nonce scalars with the given reduced affine x-coordinate. -/
noncomputable def p256NonceFiber (r : P256Scalar) : Finset P256Scalar :=
  Finset.univ.filter fun k => k ≠ 0 ∧ p256XModOrder (k • p256Generator) = r

/-- A reduced x-coordinate has at most four nonzero nonce preimages. -/
theorem p256NonceFiber_card (r : P256Scalar) : (p256NonceFiber r).card ≤ 4 := by
  have hInj : Set.InjOn nonceTag (↑(p256NonceFiber r)) := by
    intro a ha b hb eq
    obtain ⟨ha0,har⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb0,hbr⟩ := (Finset.mem_filter.mp hb).2
    have ka : a • p256Generator ≠ 0 := smul_ne_zero ha0 p256Generator_ne_zero
    have kb : b • p256Generator ≠ 0 := smul_ne_zero hb0 p256Generator_ne_zero
    have he : a • p256Generator = b • p256Generator := by
      apply p256Compress_injective
      unfold nonceTag at eq
      have hr := har.trans hbr.symm
      cases hA : a • p256Generator with
      | zero => exact (ka hA).elim
      | some x y hxy =>
        cases hB : b • p256Generator with
        | zero => exact (kb hB).elim
        | some t z htz =>
          rw [hA,hB] at hr eq
          change (x.val : P256Scalar) = (t.val : P256Scalar) at hr
          have hMod := congrArg ZMod.val hr
          rw [ZMod.val_natCast, ZMod.val_natCast] at hMod
          have hHigh := congrArg Prod.fst eq
          have hSign := congrArg Prod.snd eq
          change decide (p256Order ≤ x.val) = decide (p256Order ≤ t.val) at hHigh
          have heq : x = t := ZMod.val_injective tomOrder
            (equal_x_by_residue x.val_lt t.val_lt hMod (decide_eq_decide.mp hHigh))
          subst t
          simpa only [p256Compress, Option.some.injEq, Prod.mk.injEq, true_and] using hSign
    have hsub : (a-b) • p256Generator = 0 := by rw [sub_smul,he,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right p256Generator_ne_zero)
  exact (Finset.card_le_card_of_injOn nonceTag (fun _ _ => Finset.mem_univ _) hInj).trans (by decide)

open Classical in
/-- The probability denominator in the randomized honest-device reduction is at least n−9
for every digest and registered nonzero P-256 signing secret. -/
theorem p256_usableNonces_lower (d h : P256Scalar) (hd : d ≠ 0) :
    p256Order - 9 ≤ Fintype.card ↥(Signing.usableNonces p256XModOrder p256Generator d h) := by
  let U := Signing.usableNonces p256XModOrder p256Generator d h
  let bad := insert 0 (p256NonceFiber 0 ∪ p256NonceFiber (-h/d))
  have hcover : (Finset.univ : Finset P256Scalar) ⊆ U ∪ bad := by
    intro u _
    classical
    by_cases hU : u ∈ U
    · exact Finset.mem_union.mpr (Or.inl hU)
    apply Finset.mem_union.mpr; right
    by_cases hu : u = 0
    · simp [bad,hu]
    · apply Finset.mem_insert_of_mem
      by_cases hr : p256XModOrder (u • p256Generator) = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hr⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, hu, (eq_div_iff hd).mpr ?_⟩
        have hz : h + p256XModOrder (u • p256Generator) * d = 0 := by
          by_contra hne
          apply hU
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, hu, smul_ne_zero hu p256Generator_ne_zero, hr, div_ne_zero hne hu⟩
        exact eq_neg_of_add_eq_zero_right hz
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le ..)
  have hb := Finset.card_insert_le (0 : P256Scalar) (p256NonceFiber 0 ∪ p256NonceFiber (-h/d))
  have hu := Finset.card_union_le (p256NonceFiber 0) (p256NonceFiber (-h/d))
  have h0 := p256NonceFiber_card 0
  have h1 := p256NonceFiber_card (-h/d)
  rw [Finset.card_univ, ZMod.card] at hcard
  rw [Fintype.card_coe]
  change p256Order - 9 ≤ U.card
  change _ ≤ U.card + (insert 0 (p256NonceFiber 0 ∪ p256NonceFiber (-h/d))).card at hcard
  omega

end DeviceBinding

import CredProofs.Lemmas.Primality

/-! P2.1. The scalar type has no date restriction. Only the authenticated
record supplies bounds. The representative comparison is ordinary Nat order. -/
namespace CredProofs.DateDomain

variable {r : ℕ} [NeZero r]

theorem backward {a b : ZMod r} (lt : b.val < a.val) :
    (b - a).val = r - (a.val - b.val) := by
  have : NeZero (a - b) := ⟨sub_ne_zero.mpr (fun e => lt.ne (congrArg ZMod.val e.symm))⟩
  rw [← neg_sub a b, ZMod.val_neg_of_ne_zero, ZMod.val_sub lt.le]

/-- Pointwise condition. In the reverse direction equality at the threshold
already produces a short difference. -/
theorem pointwise (D : ℕ) (a b : ZMod r) :
    ((b - a).val ≤ D ↔ a.val ≤ b.val) ↔
      (a.val ≤ b.val → b.val - a.val ≤ D) ∧
      (b.val < a.val → a.val - b.val + D < r) := by
  rcases le_or_gt a.val b.val with le|lt
  · rw [ZMod.val_sub le]
    omega
  · rw [backward lt]
    omega

/-- Only the earlier date requires an upper bound for soundness. -/
theorem sound {D : ℕ} {a b : ZMod r} (first : a.val + D < r)
    (short : (b - a).val ≤ D) : a.val ≤ b.val := by
  by_contra! h
  rw [backward h] at short
  omega

theorem complete {D : ℕ} {a b : ZMod r} (last : b.val ≤ D)
    (ordered : a.val ≤ b.val) : (b - a).val ≤ D := by
  rw [ZMod.val_sub ordered]
  exact (Nat.sub_le _ _).trans last

/-- Exact, uniformly over two possibly different authenticated date domains. -/
theorem rectangle (A B D : ℕ) (ha : A < r) (hb : B < r) :
    (∀ a b : ZMod r, a.val ≤ A → b.val ≤ B →
      ((b-a).val ≤ D ↔ a.val ≤ b.val)) ↔ B ≤ D ∧ (A = 0 ∨ A + D < r) := by
  constructor
  · intro h
    have e := (pointwise D 0 (B : ZMod r)).mp
      (h 0 B (by simp) (ZMod.val_cast_of_lt hb).le)
    have f := (pointwise D (A : ZMod r) 0).mp
      (h A 0 (ZMod.val_cast_of_lt ha).le (by simp))
    rw [ZMod.val_zero, ZMod.val_cast_of_lt hb] at e
    rw [ZMod.val_zero, ZMod.val_cast_of_lt ha] at f
    omega
  · rintro ⟨maxB,safe⟩ a b a' b'
    exact (pointwise D a b).mpr ⟨by omega,by omega⟩

theorem square (D : ℕ) (lt : D < r) :
    (∀ a b : ZMod r, a.val ≤ D → b.val ≤ D →
      ((b-a).val ≤ D ↔ a.val ≤ b.val)) ↔ 2*D < r := by
  rw [rectangle D D D lt lt]
  omega

theorem wrapped {D : ℕ} (pos : 0 < D) (lt : D < r) :
    (0 - (-1 : ZMod r)).val ≤ D ∧ ¬ (-1 : ZMod r).val ≤ (0 : ZMod r).val := by
  have one : (1 : ZMod r).val = 1 := by rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have : NeZero (1 : ZMod r) := ⟨fun h => by rw [h,ZMod.val_zero] at one; omega⟩
  rw [zero_sub, neg_neg, ZMod.val_neg_of_ne_zero,one,ZMod.val_zero]
  omega

end CredProofs.DateDomain

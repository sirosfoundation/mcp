import CredProofs.Security.Honest.Trial

/-! App. C. Count zero residues by the quotient of a raw word. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.Wide
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest

theorem count {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : Nat)
    [CharP F (Fintype.card F)] (fits : Fintype.card F ≤ k+1) :
    probability (ProbComp.uniformFin k) (fun w => (w.val : F) = 0) ≤
      2 / (Fintype.card F : Cost) := by
  let r := Fintype.card F
  have bound : (Finset.univ.filter (fun w : Fin (k+1) => (w.val : F) = 0)).card ≤ k/r+1 := by
    rw [← Fintype.card_subtype]
    let W := {w : Fin (k+1) // (w.val : F) = 0}
    let code : W → Fin (k/r+1) := fun w =>
      ⟨w.val.val / r,Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ w.val.isLt))⟩
    have eq (a : W) : r * (code a).val = a.val.val := by
      exact Nat.mul_div_cancel' ((CharP.cast_eq_zero_iff F r a.val.val).mp a.property)
    have inj : Function.Injective code := fun a b e =>
      Subtype.ext (Fin.ext (by rw [← eq a,← eq b,e]))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code inj
  have scale : (k/r+1)*r ≤ 2*(k+1) := by
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (le_trans (Nat.div_mul_le_self k r) (Nat.le_succ k)) fits
  rw [probability,ProbComp.prEvent_uniformFin, ← Nat.cast_succ]
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm _ ((k+1 : ℕ) : Cost),
    ← mul_div_assoc,ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) (.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm _ 2]
  exact_mod_cast (le_trans (Nat.mul_le_mul_right r bound) scale)

theorem word_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [CharP F (Fintype.card F)] (fits : Fintype.card F ≤ 2^192 * 2^192) :
    probability word (fun w => decode (F := F) w = 0) ≤ 2 / (Fintype.card F : Cost) :=
  count (F := F) (2^192 * 2^192 - 1) fits

end CredProofs.Security.Honest.Wide

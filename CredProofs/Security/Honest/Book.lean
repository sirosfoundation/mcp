import CredProofs.Security.Honest.Wide

/-! App. C. Combine all BBS refusal charges, including a two-residue upper bound for decoding. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.Book
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest

theorem product (a b : Cost) (ha : a ≤ 1) (hb : b ≤ 1) :
    1-a*b ≤ (1-a)+(1-b) := by
  rw [tsub_le_iff_right]
  calc
    1 = (1-a) + a * ((1-b)+b) := by
      rw [tsub_add_cancel_of_le hb,mul_one,tsub_add_cancel_of_le ha]
    _ ≤ _ := by
      rw [mul_add, ← add_assoc]
      exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left' ha)) le_rfl

theorem power (a : Cost) (n : Nat) :
    1 - (1-a)^n ≤ n*a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (product _ _ (pow_le_one' tsub_le_self n) tsub_le_self).trans
      (add_le_add ih tsub_tsub_le)

theorem bound {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F (Fintype.card F)]
    (pm : Bool) (fits : Fintype.card F ≤ 2^192 * 2^192) :
    let r : Cost := Fintype.card F
    let a := 1-r⁻¹
    let q := probability word (fun w => decode (F:=F) w ≠ 0)
    1 - (1 - 2/r) * (a^width pm * (q * (a^(8+width pm) * a^pm.toNat))) ≤
      (18 + 3*(pm.toNat : Cost)) / r := by
  intro r a q
  have hq : q ≤ 1 := prEvent_le_one _
  have small : 1 - q ≤ 2/r := by
    have eq : q = 1 - probability word (fun w => decode (F:=F) w = 0) :=
      prEvent_not_eq_one_sub _ _
    rw [eq]
    exact tsub_tsub_le.trans (Wide.word_bound fits)
  have ha (n : Nat) : a^n ≤ 1 := pow_le_one' tsub_le_self n
  have last := mul_le_one' (ha (8+width pm)) (ha pm.toNat)
  have tail := mul_le_one' hq last
  refine (product _ _ tsub_le_self (mul_le_one' (ha (width pm)) tail)).trans ?_
  refine (add_le_add (show (1:Cost)-(1-2/r) ≤ 2/r from tsub_tsub_le) (product _ _ (ha _) tail)).trans ?_
  refine (add_le_add le_rfl (add_le_add (power _ _) (product _ _ hq last))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add small (product _ _ (ha _) (ha _))))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add le_rfl (add_le_add (power _ _) (power _ _))))).trans ?_
  simp only [width,div_eq_mul_inv,Nat.cast_add,Nat.cast_ofNat]
  refine le_trans (b := (16 + 3*(pm.toNat : Cost))*r⁻¹) (le_of_eq (by ring)) ?_
  exact mul_le_mul' (add_le_add (by norm_num) le_rfl) le_rfl

end CredProofs.Security.Honest.Book

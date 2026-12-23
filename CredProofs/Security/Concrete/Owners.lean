import CredProofs.Security.Concrete.Records

/-! §VII.C. Choose a single supported holder for either one vector or two vectors with different dates. -/
namespace CredProofs.Security.Concrete.Owners
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.Records
noncomputable section

variable {G : Type} [AddCommGroup G] [Module Fr G]

def usable (scope base : G) (z : Fr) (m : Vector6) :=
  admits m = true ∧ (m 1).val ≤ 40176 ∧ Pseudonym.valid scope base (Pseudonym.nym z scope m)

theorem dated (z : Fr) (scope base : G) (nz : scope ≠ 0) (hb : base ≠ 0) :
    ∃ m w, m 1 = (1 : Fr) ∧ m 2 ≠ m 1 ∧ m 1 ≠ w 1 ∧
      usable scope base z m ∧ usable scope base z w := by
  obtain ⟨a,ok⟩ := records z scope base nz hb
  obtain ⟨b,small,h0,h1⟩ := choose (z * 2) base nz
  have two : (2 : Fr) ≠ 0 := by decide
  have ne : b ≠ 0 := by rcases small with rfl|rfl|rfl <;> decide
  let m := record a 0
  let w : Vector6 := ![0,2,b,0,0,0]
  have yes := ok 0
  exact ⟨m,w,rfl,yes.2.2.1,by change (1 : Fr) ≠ 2; decide,
    ⟨yes.1,yes.2.2.2⟩,⟨(admission w).mpr ⟨two,ne⟩,by change (2 : Fr).val ≤ 40176; decide,
    nz,hb,h0,h1⟩⟩

theorem shared (H B : G) (Y : Fin 6 → G) (hh : H ≠ 0) (m w : Vector6) :
    ∃ t : Frˣ, Keyed.numerator B Y (t.val • H) m ≠ 0 ∧
      Keyed.numerator B Y (t.val • H) w ≠ 0 := by
  let num (v : Vector6) (a : Fr) := Keyed.numerator B Y (a • H) v
  have uniq (v : Vector6) (i j : Fr) (hi : num v i = 0) (hj : num v j = 0) : i = j :=
    smul_left_injective Fr hh (add_left_cancel (add_right_cancel
      (show Keyed.numerator B Y (i • H) v = Keyed.numerator B Y (j • H) v
       from hi.trans hj.symm)))
  by_contra! h
  have bad (a : Fr) (ok : a ≠ 0) : num m a = 0 ∨ num w a = 0 :=
    or_iff_not_imp_left.mpr (h (Units.mk0 a ok))
  rcases bad 1 one_ne_zero with a|a <;>
    rcases bad 2 (by decide) with b|b <;>
    rcases bad 3 (by decide) with c|c <;>
    first | exact (by decide : (1 : Fr) ≠ 2) (uniq _ _ _ a b)
          | exact (by decide : (1 : Fr) ≠ 3) (uniq _ _ _ a c)
          | exact (by decide : (2 : Fr) ≠ 3) (uniq _ _ _ b c)

variable [DecidableEq G]
theorem positive (U H B : G) (Y : Fin 6 → G) (g b : G) (k t : Frˣ) (m : Vector6)
    (num : Keyed.numerator B Y (t.val • H) m ≠ 0) :
    ∃ sig, 0 < probability ((sharp U H B Y g b).sign k (t.val • H,m)) (· = some sig) := by
  let y := Keyed.numerator B Y (t.val • H) m
  refine ⟨(k.val⁻¹ • y,0),(prEvent_pos_iff _ _).mpr ⟨_,?_,rfl⟩⟩
  change some _ ∈ support (Keyed.issue (draw Fr) B Y k.val (t.val • H) m)
  unfold Keyed.issue
  rw [mem_support_bind_iff]
  refine ⟨0,full _,?_⟩
  have no : (Keyed.numerator B Y (t.val • H) m == 0 || k.val + 0 == 0) = false := by
    rw [add_zero,beq_eq_false_iff_ne.mpr num,beq_eq_false_iff_ne.mpr k.ne_zero]
    rfl
  dsimp only
  rw [no,ite_eq_right (by decide),add_zero,support_pure]
  rfl

end

end CredProofs.Security.Concrete.Owners

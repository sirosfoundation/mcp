import CredProofs.Security.Concrete.Registration
import CredProofs.Schemes.Pseudonym

/-! §VII.A. One date, two nonzero ordered seeds and well-formed pseudonyms for arbitrary registered scopes. -/
namespace CredProofs.Security.Concrete.Records
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration
noncomputable section

variable {G : Type} [AddCommGroup G] [Module Fr G]

def record (a d : Fr) : Vector6 := ![d,1,a,0,0,0]

def seedPoint (scope : G) (z a : Fr) := (a+z) • scope

def ready (z : Fr) (scope base : G) (m : Vector6) : Prop :=
  admits m = true ∧ m 1 = 1 ∧ m 2 ≠ m 1 ∧ (m 1).val ≤ 40176 ∧
  Pseudonym.valid scope base (Pseudonym.nym z scope m)

theorem nym_injective {scope : G} (z : Fr) (nz : scope ≠ 0) : Function.Injective (seedPoint scope z) := by
  exact fun _ _ he => add_right_cancel (smul_left_injective Fr nz he)

theorem choose {scope : G} (z : Fr) (base : G) (nz : scope ≠ 0) :
    ∃ a : Fr, (a = 2 ∨ a = 3 ∨ a = 4) ∧ seedPoint scope z a ≠ 0 ∧ seedPoint scope z a ≠ base := by
  by_contra! h
  have bad (a : Fr) (inSet : a = 2 ∨ a = 3 ∨ a = 4) :
      seedPoint scope z a = 0 ∨ seedPoint scope z a = base := or_iff_not_imp_left.mpr (h a inSet)
  have different (a b : Fr) (diff : a ≠ b) : seedPoint scope z a ≠ seedPoint scope z b :=
    fun e => diff (nym_injective z nz e)
  have d23 := different 2 3 (by decide)
  have d24 := different 2 4 (by decide)
  have d34 := different 3 4 (by decide)
  rcases bad 2 (Or.inl rfl) with h2|h2 <;>
    rcases bad 3 (Or.inr (Or.inl rfl)) with h3|h3 <;>
    rcases bad 4 (Or.inr (Or.inr rfl)) with h4|h4 <;>
    first | exact d23 (h2.trans h3.symm) | exact d24 (h2.trans h4.symm) |
      exact d34 (h3.trans h4.symm)

theorem numerator (P Q : G) (Y : Fin 6 → G) (dom a : Fr) (hy : Y 0 ≠ 0) :
    ∃ d : Fr, Relations.messageBase P Q Y dom (record a d) ≠ 0 := by
  by_cases z : Relations.messageBase P Q Y dom (record a 0) = 0
  · refine ⟨1,fun h => ?_⟩
    apply hy
    have same := add_left_cancel (show P + dom • Q + _ =
      P + dom • Q + _ from (show Relations.messageBase P Q Y dom (record a 1) =
        Relations.messageBase P Q Y dom (record a 0) from h.trans z.symm))
    conv_lhs at same => rw [Fin.sum_univ_succ]
    conv_rhs at same => rw [Fin.sum_univ_succ]
    have rest : (fun i : Fin 5 => record a 1 i.succ • Y i.succ) =
        (fun i : Fin 5 => record a 0 i.succ • Y i.succ) := by
      funext i
      fin_cases i <;> rfl
    rw [rest] at same
    have hd : (1 : Fr) • Y 0 = (0 : Fr) • Y 0 :=
      add_right_cancel same
    simpa using hd
  · exact ⟨0,z⟩

theorem records (z : Fr) (scope base : G) (nz : scope ≠ 0) (hb : base ≠ 0) :
    ∃ a : Fr, ∀ d : Fr, ready z scope base (record a d) := by
  obtain ⟨a,small,live,diff⟩ := choose z base nz
  have ha : a ≠ 0 ∧ a ≠ 1 := by rcases small with rfl|rfl|rfl <;> decide
  refine ⟨a,fun d => ⟨(admission _).mpr ⟨one_ne_zero,ha.1⟩,rfl,ha.2,?_,nz,hb,?_⟩⟩
  · change (1 : Fr).val ≤ 40176
    decide
  · change (a + z * 1) • scope ≠ 0 ∧ (a + z * 1) • scope ≠ base
    rw [mul_one]
    exact ⟨live,diff⟩

end

end CredProofs.Security.Concrete.Records

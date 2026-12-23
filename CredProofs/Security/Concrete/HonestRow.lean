import CredProofs.Security.Concrete.HonestRates
import CredProofs.Security.Concrete.Records

/-! App. C.B–C. A single input works for all three request digests. One disclosed field remains available to satisfy the BBS base test. -/
namespace CredProofs.Security.Concrete.HonestRow
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Records Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]

def fields (pm : Bool) (a d : Nat) : Fin 6 → Nat :=
  ![d,if pm then 7 else 1,a,1,0,0]

def request (pm : Bool) (g h scope base : G) (z : Fr)
    (hash : N → Fr → (Fin (width pm) → G) → D) : Request Fr G N D pm :=
  ⟨g,h,scope,base,z,0,40176,15,hash⟩

theorem suitable (pm : Bool) (g h scope base : G) (z : Fr)
    (ng : g ≠ 0) (nh : h ≠ 0) (nz : scope ≠ 0) (nb : base ≠ 0)
    (cyclic : ∀ y : G, ∃ a : Fr, a • h = y) :
    ∃ a : Nat, ∀ (d : Nat) (N D : Type) (hash : N → Fr → (Fin (width pm) → G) → D),
      (request pm g h scope base z hash).eligible (fields pm a d) := by
  obtain ⟨u,small,good,diff⟩ := choose z base nz
  have found : ∃ a : Nat, (a : Fr) = u ∧ a ≠ 0 ∧ a ≠ 1 ∧ u ≠ 0 ∧ u ≠ 1 := by
    rcases small with rfl|rfl|rfl
    · exact ⟨2,by decide⟩
    · exact ⟨3,by decide⟩
    · exact ⟨4,by decide⟩
  obtain ⟨a,au,an,ad,un,ud⟩ := found
  refine ⟨a,fun d N D hash => ?_⟩
  refine ⟨?_,ng,nh,cyclic,(by decide : 0 < (40176 : Nat)),
    (by decide : 40176 < (2 : Nat)^32),Nat.zero_le _,?_,?_,?_⟩
  · cases pm
    · exact ⟨⟨rfl,ad,by change 1 ≤ 40176; decide⟩,rfl,rfl⟩
    · change separateInput (fields true a d) ∧ (a : Fr) ≠ 0 ∧
        ((1 : Nat) : Fr) ≠ 0 ∧ (a : Fr) ≠ ((1 : Nat) : Fr) ∧
        Pseudonym.valid scope base (((a : Fr) + z * ((1 : Nat) : Fr)) • scope)
      rw [au,Nat.cast_one,mul_one]
      exact ⟨⟨rfl,an,one_ne_zero,ad⟩,un,one_ne_zero,ud,nz,nb,good,diff⟩
  · change (if pm then 7 else 1) ≤ 40176
    cases pm <;> decide
  · change 15+1 = Nat.size (40176-0)
    decide
  · change (Date.weights 15 (40176-0) (Fin.last 15) : Fr) ≠ 0
    rw [Date.weights,Fin.snoc_last]
    decide

theorem numerator (pm : Bool) (P Q : G) (Y : Fin 6 → G) (dom : Fr) (a : Nat) (hy : Y 0 ≠ 0) :
    ∃ d : Nat, Relations.messageBase P Q Y dom (encode Fr (fields pm a d)) ≠ 0 := by
  let m := fun d => encode Fr (fields pm a d)
  by_cases z : Relations.messageBase P Q Y dom (m 0) = 0
  · refine ⟨1,fun h => ?_⟩
    apply hy
    have same := add_left_cancel (show P + dom • Q + _ =
      P + dom • Q + _ from (show Relations.messageBase P Q Y dom (m 1) =
        Relations.messageBase P Q Y dom (m 0) from h.trans z.symm))
    conv_lhs at same => rw [Fin.sum_univ_succ]
    conv_rhs at same => rw [Fin.sum_univ_succ]
    have rest : (fun i : Fin 5 => m 1 i.succ • Y i.succ) =
        (fun i : Fin 5 => m 0 i.succ • Y i.succ) := by
      funext i
      fin_cases i <;> rfl
    rw [rest] at same
    have hd : ((1 : Nat) : Fr) • Y 0 = ((0 : Nat) : Fr) • Y 0 :=
      add_right_cancel same
    simpa using hd
  · exact ⟨0,z⟩

end

end CredProofs.Security.Concrete.HonestRow

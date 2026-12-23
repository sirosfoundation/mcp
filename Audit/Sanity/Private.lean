import Audit.Sanity.UnitSample
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Installation

theorem calibrated : s.Accurate (sim false) 0 :=
  fun _ _ _ _ => le_of_eq (dd _)
theorem familyPrivate : s.familyPrivate (fs false) 0 :=
  fun _ _ _ _ _ _ => le_of_eq (dd _)
theorem coreOk (k : (auth True).Key) (u : c.Parameter) (z : CoreInput c Unit F.Context 1 1)
    (v : CoreWitness c (auth True) 1) : s.core.failure k u z v = 0 := by
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  intro r h
  have he := OracleComp.eq_of_mem_support_pure ((),some false) (y := r) h
  cases he
  exact fun bad => bad ⟨false,rfl,trivial⟩
def ans : F.Answers mem :=
  Fin.cases (motive := fun _ : Fin 2 => Option Bool) (some false)
    (Fin.cases (motive := fun _ : Fin 1 => Option Bool) (some false)
      (fun i => Fin.elim0 i))
theorem wins (i : Fin 2) : ans i = some false := by fin_cases i <;> rfl
theorem reliable : s.Reliable 0 := by
  intro k z v he
  apply le_of_eq
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  intro r hr
  have eq := OracleComp.eq_of_mem_support_pure (((),(),fun _ => ()),msg,some false,ans) (y := r) hr
  cases eq
  exact fun bad => bad ⟨he.1,⟨false,rfl,trivial⟩,fun i => ⟨false,wins i,trivial⟩⟩
theorem headOK (k : Unit) (z : Statement F Unit) (v : Witness F (auth True)) :
    s.headFailure k z v = 0 := by
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  intro r hr
  have eq := OracleComp.eq_of_mem_support_pure (((),(),fun _ => ()),msg,some false,ans) (y := r) hr
  cases eq
  exact fun bad => bad ⟨false,rfl,trivial⟩

-- POS Th.directPrivacy
example : instance% (fun h : Th.directPrivacy =>
    h s () (hs false) (fs false) (fun b => b = sim false) 0 0) := by
  rw [zero_add]
  exact ⟨visible,hid,priv,familyPrivate,rfl,sim false,rfl,law _,calibrated⟩

-- POS Lem.memberPrivacy
example : instance% (fun h : Lem.memberPrivacy => h F mem (ps false) (fun _ => 0)) := by
  refine ⟨fun _ _ _ _ _ _ => le_of_eq (dd _),fun u z v _ _ _ => ?_⟩
  rw [Finset.sum_const_zero]
  exact le_of_eq (dd _)

-- POS Lem.memberDirect
example : instance% (fun h : Lem.memberDirect =>
    h s () (hs false) (ps false) (fun _ => True) 0 (fun _ => 0)) := by
  simp only [Finset.sum_const_zero,zero_add]
  exact ⟨hid,priv,fun _ _ _ _ _ _ => le_of_eq (dd _),trivial,sim false,trivial,law _,calibrated⟩

-- POS Lem.realCost
example : instance% (fun h : Lem.realCost => h good good req inp inp) :=
  ⟨ok,ok,⟨rfl,fun _ _ => rfl⟩,by rw [dd,dd]⟩

-- POS Lem.simulatedCost
example : instance% (fun h : Lem.simulatedCost => h (pure true) (pure false) (fun _ => pure ())) := by
  simp [apart (show true ≠ false by decide),apart (show (true,()) ≠ (false,()) by decide)]

-- POS Lem.restoreDummy
example : instance% (fun h : Lem.restoreDummy => h s () (hs false) (fs false) x) := law _

-- POS Transfer.reliability
example : instance% (fun h : Transfer.reliability => h good good 0 0 0) := by
  simp only [zero_add]
  exact ⟨reliable,fun _ y a => ⟨y,a,le_of_eq (dd _)⟩,
    fun _ _ _ => le_of_eq (headOK _ _ _),reliable⟩

-- POS Transfer.privacy
example : instance% (fun h : Transfer.privacy => h good good (sim false) (sim false) (hs false) 0 0 0 0) := by
  simp only [zero_add]
  exact ⟨calibrated,fun _ y a => ⟨y,a,le_of_eq (dd _),le_of_eq (dd _)⟩,priv,
    fun _ _ _ => law _,calibrated⟩

-- POS Th.reuse
example :
    instance% (fun h : Th.reuse => h.1 good good 0 0 0) ∧
    instance% (fun h : Th.reuse => h.2 good good (sim false) (sim false) (hs false) 0 0 0 0) := by
  simp only [zero_add]
  exact ⟨⟨reliable,fun _ y a => ⟨y,a,le_of_eq (dd _)⟩,
    fun _ _ _ => le_of_eq (headOK _ _ _),reliable⟩,
    ⟨calibrated,fun _ y a => ⟨y,a,le_of_eq (dd _),le_of_eq (dd _)⟩,priv,
    fun _ _ _ => law _,calibrated⟩⟩

-- POS Cor.selected
example : premises% (fun h : Cor.selected => h good good req inp inp) :=
  ⟨ok,ok,⟨rfl,fun _ _ => rfl⟩,hid,trivial⟩

-- POS Cor.fail
example : instance% (fun h : Cor.fail => h good good 0 0 0) := by
  simp only [mul_zero,add_zero,min_eq_right zero_le_one]
  exact ⟨zero_le_one,reliable,fun _ y a => ⟨y,a,le_rfl⟩,
    fun _ _ _ _ _ _ _ => le_of_eq (coreOk _ _ _ _),reliable⟩

-- POS Lem.sandwich
example : premises% (fun h : Lem.sandwich => h s () x w) := ⟨ok,trivial⟩

-- POS Lem.memberPerfect
example : instance% (fun h : Lem.memberPerfect =>
    h s () (hs false) (ps false) (fun _ => True) 0 (fun _ => 0)) := by
  simp only [Finset.sum_const_zero,zero_add]
  refine ⟨fun k u z v _ _ _ => (coreOk k u z v).le,?_,hid,priv,
    fun _ _ _ _ _ _ => le_of_eq (dd _),trivial,reliable,sim false,trivial,law _,calibrated⟩
  intro i u z v _ _
  apply le_of_eq
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  intro r hr
  have eq := OracleComp.eq_of_mem_support_pure ((),some false) (y := r) hr
  cases eq
  exact fun bad => bad ⟨false,rfl,trivial⟩

end Sanity

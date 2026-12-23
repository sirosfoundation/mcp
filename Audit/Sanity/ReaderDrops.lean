import Audit.Sanity.UnitSample
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Installation

-- Admitted readers are inhabited, but only readers returning none are admissible.
def silent (g : Challenge) : g.Rules :=
  ⟨fun _ _ _ => True, fun _ _ _ e => e = fun _ _ => pure none⟩
theorem accepted (u : s.Parameters) : s.verify () u x pkt :=
  ⟨ok.1,⟨false,rfl,trivial⟩,fun _ => ⟨false,rfl,trivial⟩⟩

-- NEG Th.knowledge
example : drop% 2 (fun h : Th.knowledge => h s id 3 scale (programs (silent _)) 0 0 0) := by
  refine ⟨qual,?_,?_⟩
  · intro cl
    have eq := ((cl Unit (pure ()) writer trivial).2 readers ⟨trivial,trivial⟩).1
    have ne : (pure (some w) : Law (Option (Witness F (auth True)))) ≠ pure none := by
      intro contra
      have ex := congrArg (fun p => probability p (· = none)) contra
      simp at ex
    exact ne (congrFun (congrFun eq ((),(),fun _ => ())) ())
  · intro know
    obtain ⟨e,he,lo⟩ := know Unit (pure ()) writer trivial
    change e = fun _ _ => pure none at he
    subst e
    have eq : (s.trial id).miss (pure ()) writer (fun _ _ => pure none) = 1 := by
      apply (OracleComp.prEvent_eq_one_iff _ _).2
      intro r hr
      have he := OracleComp.eq_of_mem_support_pure
        (((),(),fun _ => ()),(x,pkt),none) (y := r) hr
      cases he
      exact ⟨accepted _,fun ⟨_,bad,_⟩ => by cases bad⟩
    simp only [Pi.zero_apply] at lo
    rw [eq] at lo
    simp at lo

-- NEG Th.issue
example : drop% 3 (fun h : Th.issue => h (start True) Unit 1 (wallet True) 3 scale (access fun e => e = fun _ _ => pure none) (access fun _ => True) 0 0 0) := by
  refine ⟨publicVectors,qual,?_,?_⟩
  · intro cl
    let rr : s.Readers ((start True).Tape Unit) :=
      ⟨fun _ _ => pure (some cv),fun _ _ => pure (some fv)⟩
    have eq := (cl.2 rr ⟨trivial,trivial⟩).1.1
    have ne : (pure (some (w,msg)) : Law (Option (Evidence F (auth True)))) ≠ pure none := by
      intro contra
      have ex := congrArg (fun p => probability p (· = none)) contra
      simp at ex
    exact ne (congrFun (congrFun eq ((),(),fun _ => ())) ((),(),()))
  · rintro ⟨e,rfl,_,_,lo⟩
    have miss : (start True).miss (wallet True) (fun _ _ => pure none) = 1 := by
      apply (OracleComp.prEvent_eq_one_iff _ _).2
      intro r hr
      have he := OracleComp.eq_of_mem_support_pure
        (((),(),fun _ => ()),((),(),()),[msg],none) (y := r) hr
      cases he
      exact ⟨⟨trivial,accepted _⟩,fun ⟨_,bad,_⟩ => by cases bad⟩
    have ff : (start True).forge ((start True).forward (wallet True) (fun _ _ => pure none)) = 0 := by
      apply (OracleComp.prEvent_eq_zero_iff _ _).2
      intro r hr
      have he := OracleComp.eq_of_mem_support_pure ((),[msg],none) (y := r) hr
      cases he
      exact fun ⟨_,bad,_⟩ => by cases bad
    simp only [Pi.zero_apply] at lo
    rw [miss,ff] at lo
    simp at lo
end Sanity

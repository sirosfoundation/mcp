import CredProofs.Paper.Generic.Limits

/-! §VI.D. A check that omits its predicate can be masked by a restriction of the original relation. Only the finite test is at issue. -/
namespace CredProofs.Theory.Reuse.Masked
open OracleComp ENNReal Model Model.Installation Primitives

open Model.Examples

theorem always_true : (maskedGame false).Knowledge (unrestricted _) 0 := by
  intro T t p _
  refine ⟨fun _ _ => pure (some true),trivial,le_of_eq ?_⟩
  apply (prEvent_eq_zero_iff _ _).mpr
  rintro z hw ⟨_,bad⟩
  simp only [Challenge.run,mem_support_bind_iff,mem_support_pure_iff] at hw
  obtain ⟨_,_,_,_,_,rfl,rfl⟩ := hw
  exact bad ⟨true,rfl,rfl,rfl⟩

theorem no_reader : ¬ (maskedGame true).Knowledge (unrestricted _) 0 := by
  intro all
  obtain ⟨reader,_,ok⟩ := all Unit (pure ()) (fun _ _ => (false,false)) trivial
  have one : (maskedGame true).miss (pure ()) (fun _ _ => (false,false)) reader = 1 := by
    apply (prEvent_eq_one_iff _ _).mpr
    intro out h
    obtain ⟨w,_,rest⟩ := (mem_support_bind_iff _ _ _).mp
      (show out ∈ support (reader () () >>= fun w => pure ((),(false,false),w)) from h)
    have law := eq_of_mem_support_pure _ rest
    cases law
    exact ⟨⟨rfl,trivial⟩,fun ⟨_,_,eq1,eq2⟩ => Bool.noConfusion (eq1.symm.trans eq2)⟩
  exact one_ne_zero (one.symm.trans (le_antisymm ok zero_le))

theorem honest_only : Paper.Ex.honestOnly :=
  ⟨by simp [maskedClaim,maskedCheck,maskedAuth],always_true,no_reader⟩

end CredProofs.Theory.Reuse.Masked

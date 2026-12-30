import CredProofs.Theory.Append.Projection

/-! §IV.E. The added predicate compares against the old presentation's own
openings. No log or authentication oracle is needed to choose the conflict. -/
namespace CredProofs.Theory.Append.Assembly
open Model Model.Installation Primitives OracleComp

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (d : Addition f)

theorem agree_or_report (q : d.family.Request) (k : a.Key) (u : c.Parameter)
    (i : I) (C : Fin N → c.Word) (w : Evidence f a) (r : d.star.Witness)
    (l : opens k u (i,d.prior q) C w)
    (ok : d.native.localRelation u (0 : Fin 1)
      ((d.atRequest q).question (d.prior q) C) r) :
    r.values = w.1.messages ∘ d.family.selected q 0 ∨
      succeeds (c.conflict u) (d.report q (some w,some r)) := by
  classical
  let test := fun z : c.Opening × c.Opening => decide (z.1.1 ≠ z.2.1)
  cases eq : (d.pairs q w r).find? test with
  | none =>
    left
    funext j
    have mem : ((w.1.messages (q.positions (q.slots 0 j)),w.2 (q.slots 0 j)),
        r.values j,r.coins j) ∈ d.pairs q w r := List.mem_ofFn.mpr ⟨j,rfl⟩
    by_contra diff
    exact List.find?_eq_none.mp eq _ mem (decide_eq_true (Ne.symm diff))
  | some z =>
    right
    have diff : z.1.1 ≠ z.2.1 := of_decide_eq_true (List.find?_some (p := test) eq)
    refine ⟨z,eq,diff,?_⟩
    obtain ⟨j,he⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some eq)
    rw [← he]
    exact (congrFun l.2 (q.slots 0 j)).symm.trans (ok.2 j)

theorem appendEvidenceOrConflict : Paper.Append.appendEvidenceOrConflict := by
  intro c I L N f a d s key h z w r _ prev fresh
  refine ⟨List.length_ofFn,?_,?_⟩
  · rfl
  rcases agree_or_report d z.1.2 (key z.1.1) h.1 z.1.1 z.2.1 w r prev fresh with same|bad
  · left
    refine ⟨⟨prev.1.1,prev.1.2.1,?_⟩,prev.2⟩
    intro i
    change Fin (f.count + 1) at i
    cases i using Fin.cases with
    | zero =>
      have holds : d.rule.holds (d.family.selected z.1.2 0) (z.1.2.input 0)
          r.values r.auxiliary := fresh.1
      rw [same] at holds
      exact holds
    | succ j => exact prev.1.2.2 j
  · exact Or.inr bad

theorem recovered_or_conflict (s : Installation f a) (key : I → a.Key)
    (h : (d.install s).Parameters) (z : (d.install s).Submission)
    (o : Option (Evidence f a) × Option d.star.Witness)
    (ok : ((d.install s).openedTrial key).accepts h z)
    (prev : succeeds ((s.openedTrial key).valid (d.keepSetup s h) (d.keepSubmission s z)) o.1)
    (fresh : succeeds (d.star.valid (h.2.2 0) (d.starSubmission s h z)) o.2) :
    succeeds (((d.install s).openedTrial key).valid h z) (d.combine o) ∨
      succeeds (c.conflict h.1) (d.report z.1.2 o) := by
  obtain ⟨u,v⟩ := o
  obtain ⟨w,rfl,good⟩ : ∃ w, u = some w ∧ _ := prev
  obtain ⟨r,rfl,extra⟩ : ∃ r, v = some r ∧ _ := fresh
  exact ((appendEvidenceOrConflict d s key h z w r ok good extra).2.2).imp_left
    (fun h => ⟨d.extend w r,rfl,h⟩)

end CredProofs.Theory.Append.Assembly

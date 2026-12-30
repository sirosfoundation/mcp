import CredProofs.Paper.Generic.Addition

/-! §IV.E. The two projection laws retain all original public coordinates.
The additional member gets only its native challenge from its challenger. -/
namespace CredProofs.Theory.Append.Projection
open Model Model.Installation Model.Selection Primitives OracleComp

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (d : Addition f) (ms : f.Members)

theorem restore (x : d.family.Parameters (d.members ms)) :
    d.pack ms (fun j => x j.succ) (x 0) = x := by
  funext i
  change Fin (f.count + 1) at i
  cases i using Fin.cases <;> rfl

theorem tuple :
    d.family.setup (d.members ms) =
      (do let v ← d.system.setup
          return d.pack ms (← f.setup ms) v) := by
  unfold Family.setup
  change independent (f.count+1) _ = _
  rw [independent]
  rfl

theorem previous_faithful : (d.previous ms).faithful := by
  constructor
  · simp only [sameLaw,Addition.previous,Family.game,tuple,map_bind,map_pure,bind_assoc,pure_bind]
    refine EvalDistEq.bind_right c.setup fun u => ?_
    exact EvalDistEq.bind_bind_swap d.system.setup (f.setup ms) (fun v h => pure ((u,h),v))
  · intro h _
    exact Prod.ext rfl (restore d ms h.2)

theorem additional_faithful : (d.additional ms).faithful := by
  constructor
  · simp only [sameLaw,Addition.additional,Family.game,tuple,map_bind,map_pure,bind_assoc,pure_bind]
    exact EvalDistEq.bind_bind_swap c.setup d.system.setup (fun u y => do return (y,u,← f.setup ms))
  · intro h _
    exact Prod.ext rfl (restore d ms h.2)

theorem form {q : d.family.Request} (h : d.family.WellFormed q) :
    f.WellFormed (d.prior q) :=
  ⟨h.1,h.2.1,h.2.2.1,fun i => h.2.2.2 i.succ⟩

variable (s : Installation f a)

theorem rebuild (h : (d.install s).Parameters) :
    d.expand s (d.keepSetup s h) (h.2.2 0) = h :=
  Prod.ext rfl (Prod.ext rfl (restore d s.members h.2.2))

theorem old_first :
    (d.install s).setup =ᵈ (do let h ← s.setup
                               return d.expand s h (← d.system.setup)) := by
  change (do return (← c.setup,← s.core.setup,← d.family.setup (d.members s.members))) =ᵈ _
  rw [tuple]
  simp only [setup,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right c.setup fun u => EvalDistEq.bind_right s.core.setup fun k => ?_
  exact EvalDistEq.bind_bind_swap d.system.setup (f.setup s.members)
    (fun v h => pure (d.expand s (u,k,h) v))

theorem appendProjection : Paper.Append.appendProjection := by
  intro c I L N f a d s key
  have law := old_first d s
  constructor
  · refine ⟨(law.map (d.left s key).split).trans ?_,fun h _ => rebuild d s h⟩
    simp only [Addition.left,openedTrial,map_bind,map_pure]
    exact EvalDistEq.rfl
  · refine ⟨(law.map (d.right s key).split).trans ?_,fun h _ => rebuild d s h⟩
    simp only [Addition.right,openedTrial,Addition.star,Family.memberGame,map_bind,map_pure]
    exact EvalDistEq.bind_bind_swap s.setup d.system.setup (fun h v => pure (v,h))

theorem appendAcceptanceProjection : Paper.Append.appendAcceptanceProjection := by
  intro c I L N f a d s key h z pass
  obtain ⟨⟨reg,wf,ctx⟩,core,suite⟩ := pass
  refine ⟨⟨⟨reg,form d wf,ctx⟩,core,fun i => suite i.succ⟩,?_⟩
  exact ⟨(wf.2.2.2 0).2,suite 0⟩

end CredProofs.Theory.Append.Projection

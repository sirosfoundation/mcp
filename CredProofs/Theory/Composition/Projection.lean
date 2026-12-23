import CredProofs.Paper.Generic.Independent
import CredProofs.Paper.Generic.AppendixA

/-! §IV.B. Restore the actual prover tape before either local reader runs. -/
namespace CredProofs.Theory.Composition.Projection
open OracleComp ENNReal Model Model.Installation Primitives

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a)
    {T U : Type}

theorem core_trial_same_law_of_joint_reader (t : Law T) (k : s.Parameters → T → Law U) :
    (do
      let h ← s.core.setup
      let r ← s.coreTape t
      k (r.1,h,r.2.1) r.2.2) =ᵈ (do let h ← s.setup; let v ← t; k h v) := by
  simp only [coreTape,setup,bind_assoc,pure_bind]
  exact EvalDistEq.bind_bind_swap s.core.setup c.setup
    (fun h u => do let g ← f.setup s.members; let v ← t; k (u,h,g) v)

theorem family_trial_same_law_of_joint_reader (t : Law T) (k : s.Parameters → T → Law U) :
    (do
      let h ← (f.game s.members).draw
      let r ← s.familyTape t
      k (h.1,r.1,h.2) r.2) =ᵈ (do let h ← s.setup; let v ← t; k h v) := by
  simp only [Family.game,familyTape,setup,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  exact EvalDistEq.bind_bind_swap (f.setup s.members) s.core.setup
    (fun g h => do let v ← t; k (u,h,g) v)

theorem projected_tapes_same_law : Paper.Lem.tapeProjection := by
  intro c I L N f a s key T t p
  constructor
  · exact core_trial_same_law_of_joint_reader s t fun h v =>
      pure (h.2.1,(h.1,h.2.2,v),s.submitCore key p h.2.1 (h.1,h.2.2,v))
  · exact family_trial_same_law_of_joint_reader s t fun h v =>
      pure ((h.1,h.2.2),(h.2.1,v),s.projectFamily p (h.1,h.2.2) (h.2.1,v))

theorem projected_readers_same_law : Paper.Lem.project := by
  intro c I L N f a s key T t p e
  constructor
  · apply EvalDistEq.trans (core_trial_same_law_of_joint_reader s t fun h v => do
      let r ← e.core h.2.1 (h.1,h.2.2,v)
      return (h.2.1,s.submitCore key p h.2.1 (h.1,h.2.2,v),r))
    refine EvalDistEq.bind_right s.setup fun h => EvalDistEq.bind_right t fun v => ?_
    simp only [readBoth,bind_assoc,pure_bind]
    refine EvalDistEq.bind_right _ fun r => ?_
    exact (EvalDistEq.bind_const _ _).symm
  · apply EvalDistEq.trans (family_trial_same_law_of_joint_reader s t fun h v => do
      let r ← e.family (h.1,h.2.2) (h.2.1,v)
      return ((h.1,h.2.2),s.projectFamily p (h.1,h.2.2) (h.2.1,v),r))
    refine EvalDistEq.bind_right s.setup fun h => EvalDistEq.bind_right t fun v => ?_
    simp only [readBoth,bind_assoc,pure_bind]
    exact (EvalDistEq.bind_const _ _).symm

end CredProofs.Theory.Composition.Projection

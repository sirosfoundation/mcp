import CredProofs.Applied.DateDomain.Agreement
import CredProofs.Theory.Composition.Projection

/-! Marginals and the binding reduction. The mate reader is an analysis
tool. Only credential evidence supplies the two individual openings. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

namespace Provider
variable {s : Plan r G} (x : Provider s)

open Theory.Composition.Projection

abbrev Core (T : Type) := x.base.Reader (x.old.CoreTape T)
abbrev Mate (T : Type) := s.pairs.Reader (x.old.FamilyTape T)
abbrev Trace (T : Type) := x.old.Parameters × T × Option x.Raw × Option s.span.Proof

variable {T : Type} (t : Law T) (p : x.old.Writer T) (c : x.Core T) (m : x.Mate T)

def trace : Law (x.Trace T) := do
  let h ← x.old.setup
  let v ← t
  return (h,v,← c h.2.1 (h.1,h.2.2,v),← m (h.1,h.2.2) (h.2.1,v))

def left (z : x.Trace T) :=
  (z.1.2.1,x.old.submitCore x.key p z.1.2.1 (z.1.1,z.1.2.2,z.2.1),z.2.2.1)
def right (z : x.Trace T) :=
  ((z.1.1,z.1.2.2),x.old.projectFamily p (z.1.1,z.1.2.2) (z.1.2.1,z.2.1),z.2.2.2)
def out (z : x.Trace T) := (z.1,p z.1 z.2.1,z.2.2.1.map x.reveal)
def dispute (z : x.Trace T) := (z.1.1,x.inspect (p z.1 z.2.1) z.2.2.1 z.2.2.2)

def recover : x.earlier.Reader T := fun h v =>
  return (← c h.2.1 (h.1,h.2.2,v)).map x.reveal

def binding : s.c.Client := fun u => do
  let l ← x.core.setup
  let a ← s.f.setup s.ms
  let v ← t
  return x.inspect (p (u,l,a) v) (← c l (u,a,v)) (← m (u,a) (l,v))

theorem traceMap {U : Type} (obs : x.Trace T → U) :
    obs <$> x.trace t c m = (do
      let h ← x.old.setup
      let v ← t
      return obs (h,v,← c h.2.1 (h.1,h.2.2,v),← m (h.1,h.2.2) (h.2.1,v))) := by
  simp only [trace,map_bind,map_pure]

theorem marginals :
    x.base.run (x.old.coreTape t) (x.old.submitCore x.key p) c =ᵈ x.left p <$> x.trace t c m ∧
    s.pairs.run (x.old.familyTape t) (x.old.projectFamily p) m =ᵈ x.right p <$> x.trace t c m ∧
    x.earlier.run t p (x.recover c) =ᵈ x.out p <$> x.trace t c m := by
  erw [x.traceMap,x.traceMap,x.traceMap]
  refine ⟨?_,?_,?_⟩
  · apply EvalDistEq.trans (core_trial_same_law_of_joint_reader x.old t fun h v => do
      let r ← c h.2.1 (h.1,h.2.2,v)
      return (h.2.1,x.old.submitCore x.key p h.2.1 (h.1,h.2.2,v),r))
    refine EvalDistEq.bind_right x.old.setup fun h => EvalDistEq.bind_right t fun v => ?_
    exact EvalDistEq.bind_right _ fun _ => (EvalDistEq.bind_const _ _).symm
  · apply EvalDistEq.trans (family_trial_same_law_of_joint_reader x.old t fun h v => do
      let r ← m (h.1,h.2.2) (h.2.1,v)
      return ((h.1,h.2.2),x.old.projectFamily p (h.1,h.2.2) (h.2.1,v),r))
    exact EvalDistEq.bind_right x.old.setup fun _ => EvalDistEq.bind_right t fun _ =>
      (EvalDistEq.bind_const _ _).symm
  · simp only [Challenge.run,recover,bind_assoc,pure_bind]
    exact EvalDistEq.bind_right x.old.setup fun _ => EvalDistEq.bind_right t fun _ =>
      EvalDistEq.bind_right _ fun _ => (EvalDistEq.bind_const _ _).symm

theorem bindingLaw :
    (do let u ← s.c.setup; return (u,← x.binding t p c m u)) = x.dispute p <$> x.trace t c m := by
  simp only [binding,trace,setup,dispute,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  rfl

def guardMiss (e : x.earlier.Reader T) : Cost :=
  probability (x.earlier.run t p e) fun z =>
    x.earlier.accepts z.1 z.2.1 ∧ ¬ succeeds (x.guarded z.1 z.2.1) z.2.2

theorem recoverBound :
    x.guardMiss t p (x.recover c) ≤
      x.base.miss (x.old.coreTape t) (x.old.submitCore x.key p) c +
      s.pairs.miss (x.old.familyTape t) (x.old.projectFamily p) m +
      s.c.advantage (x.binding t p c m) := by
  obtain ⟨lc,lm,lr⟩ := x.marginals t p c m
  unfold guardMiss Challenge.miss Commitment.advantage probability
  erw [lr.prEvent_eq,prEvent_map,lc.prEvent_eq,prEvent_map,lm.prEvent_eq,prEvent_map,
    x.bindingLaw,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl))
  refine prEvent_mono _ _ _ fun z miss => ?_
  have h := miss.1
  by_cases core : succeeds (x.base.valid (x.left p z).1 (x.left p z).2.1) z.2.2.1
  · by_cases mate : succeeds (s.pairs.valid (x.right p z).1 (x.right p z).2.1) z.2.2.2
    · obtain ⟨v,hv,ok⟩ := core
      obtain ⟨y,hy,q,hq,good⟩ := mate
      rcases x.agree z.1 (p z.1 z.2.1) v q y h.1.2.1 ok good with yes|bad
      · exact False.elim (miss.2 ⟨_,congrArg (Option.map x.reveal) hv,yes⟩)
      · right
        refine ⟨x.report _ v q y,?_,bad⟩
        change (p z.1 z.2.1).2.2.2 s.index = some q at hq
        simp only [dispute,inspect,hv,hy,hq]
        rfl
    · exact .inl (.inr ⟨⟨rfl,h.1.2.1,h.2.2⟩,mate⟩)
  · exact .inl (.inl ⟨⟨h.1.1,h.2.1⟩,core⟩)

end Provider
end
end CredProofs.DateDomain

import CredProofs.Paper.Generic.Bridge
import CredProofs.Theory.Composition.Openings
import CredProofs.Theory.Composition.Projection
import CredProofs.Theory.Composition.Issuance

/-! App. B.C. Optional translation through an earlier opening reader on a common sample. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Theory.Composition.Bridge
open OracleComp ENNReal Model Model.Installation Primitives

open Converter
open scoped Classical

variable {c : Commitment} {N L : Nat} {f : Family c L N} {ms : f.Members}
  (old new : Side f ms) (d : Converter old new)
  (ko : old.Issuer → old.auth.Key) (kn : new.Issuer → new.auth.Key)
  {T : Type} (t : Law T) (p : new.installation.Writer T) (h : Seed new T)
  (r : old.installation.Parameters → Tape new h → Law (Option (Evidence f old.auth)))

abbrev Joint := new.installation.Parameters × T × h.Coin × old.core.Parameter ×
  Option (Evidence f old.auth)

def coupled : Law (Joint old new h) := do
  let pp ← new.installation.setup
  let x ← t
  let b ← h.draw
  let u ← old.core.setup
  return (pp,x,b,u,← r (pp.1,u,pp.2.2) (pp.2.1,x,b))

def previous (z : Joint old new h) : old.installation.Parameters := (z.1.1,z.2.2.2.1,z.1.2.2)
def seedTape (z : Joint old new h) : Tape new h := (z.1.2.1,z.2.1,z.2.2.1)
def localAnswer (z : Joint old new h) :=
  h.run z.1.2.1 (z.1.1,z.1.2.2,z.2.1) z.2.2.1

def oldView (z : Joint old new h) := (previous old new h z,
  translate old new d p h (previous old new h z) (seedTape old new h z),z.2.2.2.2)

def coreView (z : Joint old new h) := (z.1.2.1,
  new.installation.submitCore kn p z.1.2.1 (z.1.1,z.1.2.2,z.2.1),localAnswer old new h z)

def combined (v : Option (CoreWitness c new.auth N)) (w : Option (Evidence f old.auth)) :
    Option (Evidence f new.auth) := do
  let l ← v
  let y ← w
  return (⟨l.messages,l.credential,y.1.auxiliary⟩,l.coins)

def fullView (z : Joint old new h) := (z.1,p z.1 z.2.1,
  combined old new (localAnswer old new h z) z.2.2.2.2)

noncomputable def detect (q : f.Request) (v : Option (CoreWitness c new.auth N))
    (w : Option (Evidence f old.auth)) : Option (c.Opening × c.Opening) := do
  let l ← v
  let y ← w
  let pairs := List.ofFn fun j : Fin N =>
    ((l.messages (q.positions j),l.coins j),(y.1.messages (q.positions j),y.2 j))
  pairs.find? fun pair => decide (pair.1.1 ≠ pair.2.1)

noncomputable def candidate (z : Joint old new h) :=
  (z.1.1,detect old new (p z.1 z.2.1).1.2 (localAnswer old new h z) z.2.2.2.2)

theorem observed {V : Type} (out : Joint old new h → V) :
    out <$> coupled old new t h r = (do
      let pp ← new.installation.setup
      let x ← t
      let b ← h.draw
      let u ← old.core.setup
      let y ← r (pp.1,u,pp.2.2) (pp.2.1,x,b)
      return out (pp,x,b,u,y)) := by
  simp only [coupled,map_bind,map_pure]

theorem binding_law :
    (do let u ← c.setup; return (u,← Converter.compare old new ko t p h r u)) =
      candidate old new p h <$> coupled old new t h r := by
  erw [observed]
  simp only [Converter.compare,Converter.both,candidate,localAnswer,detect,
    Installation.setup,Side.installation,bind_assoc,pure_bind]
  iterate 6
    congr 1
    funext
  erw [bind_assoc]
  congr 1

theorem joint_law :
    (new.installation.openedTrial kn).run t p (Converter.read old new ko kn h r) =
      fullView old new p h <$> coupled old new t h r := by
  simp only [Challenge.run,openedTrial,Converter.read,Converter.both,fullView,combined,
    localAnswer,coupled,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]

theorem core_law (e : (new.installation.coreTrial kn).Reader (new.installation.CoreTape T))
    (real : realizes new kn h e) :
    (new.installation.coreTrial kn).run (new.installation.coreTape t)
      (new.installation.submitCore kn p) e =ᵈ coreView old new kn p h <$> coupled old new t h r := by
  refine EvalDistEq.trans (Projection.core_trial_same_law_of_joint_reader new.installation t
    (fun pp x => do
      let v ← e pp.2.1 (pp.1,pp.2.2,x)
      return (pp.2.1,new.installation.submitCore kn p pp.2.1 (pp.1,pp.2.2,x),v))) ?_
  erw [observed]
  dsimp only [coreView,localAnswer]
  refine EvalDistEq.bind_right new.installation.setup fun pp => EvalDistEq.bind_right t fun x => ?_
  refine EvalDistEq.trans ((show _ =ᵈ _ from real pp.2.1 (pp.1,pp.2.2,x)).symm.bind_left _) ?_
  erw [bind_map_left]
  refine EvalDistEq.bind_right h.draw fun b => ?_
  symm
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const old.core.setup _)
  refine EvalDistEq.bind_right old.core.setup fun u => ?_
  exact EvalDistEq.bind_const (r (pp.1,u,pp.2.2) (pp.2.1,x,b)) _

theorem old_law :
    (old.installation.openedTrial ko).run (tape new t h) (translate old new d p h) r =ᵈ
      oldView old new d p h <$> coupled old new t h r := by
  let observe := fun (pp : old.installation.Parameters) (x : Tape new h) => do
    let y ← r pp x
    return (pp,translate old new d p h pp x,y)
  let common := fun (u : c.Parameter) (g : f.Parameters ms) (a : old.core.Parameter)
      (x : Tape new h) => observe (u,a,g) x
  have moveOld (u : c.Parameter) := EvalDistEq.bind_bind_swap old.core.setup (f.setup ms)
    (fun a g => tape new t h >>= common u g a)
  have moveNew (u : c.Parameter) := EvalDistEq.bind_bind_swap (f.setup ms) new.core.setup
    (fun g b => do
      let x ← t
      let y ← h.draw
      let a ← old.core.setup
      common u g a (b,x,y))
  erw [observed]
  simp only [Challenge.run,openedTrial,setup,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  refine (moveOld u).trans (EvalDistEq.trans ?_ ((moveNew u).trans ?_))
  · refine EvalDistEq.bind_right (f.setup ms) fun g => ?_
    have swap := EvalDistEq.bind_bind_swap old.core.setup (tape new t h) (common u g)
    simp only [tape,bind_assoc,pure_bind] at swap ⊢
    exact swap
  · exact EvalDistEq.rfl


theorem retained (u : c.Parameter) (x : Statement f new.Issuer)
    (C : Fin N → c.Word) (y : old.Issuer)
    (v : CoreWitness c new.auth N) (w : Evidence f old.auth)
    (hv : coreRelation new.auth (kn x.1) u (coreInput x C) v)
    (hw : opens (ko y) u (y,x.2) C w) :
    succeeds (opens (kn x.1) u x C) (combined old new (some v) (some w)) ∨
    succeeds (c.conflict u) (detect old new x.2 (some v) (some w)) := by
  let pairs := List.ofFn fun j : Fin N =>
    ((v.messages (x.2.positions j),v.coins j),(w.1.messages (x.2.positions j),w.2 j))
  let test := fun pair : c.Opening × c.Opening => decide (pair.1.1 ≠ pair.2.1)
  cases eq : pairs.find? test with
  | none =>
    have same (j : Fin N) : v.messages (x.2.positions j) = w.1.messages (x.2.positions j) := by
      by_contra clash
      exact List.find?_eq_none.mp eq _
        (List.mem_ofFn.mpr ⟨j,rfl⟩) (decide_eq_true clash)
    left
    refine ⟨(⟨v.messages,v.credential,w.1.auxiliary⟩,v.coins),rfl,
      ⟨hv.1,hv.2.1,?_⟩,funext hv.2.2⟩
    intro i
    have sameAt : v.messages ∘ f.selected x.2 i = w.1.messages ∘ f.selected x.2 i :=
      funext fun j => same (x.2.slots i j)
    exact sameAt.symm ▸ hw.1.2.2 i
  | some z =>
    right
    refine ⟨z,eq,of_decide_eq_true (List.find?_some (p := test) eq),?_⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some eq)
    rw [← hj]
    exact (hv.2.2 j).symm.trans (congrFun hw.2 j)

theorem cost (ok : preserves old new d ko kn)
    (e : (new.installation.coreTrial kn).Reader (new.installation.CoreTape T))
    (real : realizes new kn h e) :
    (new.installation.openedTrial kn).miss t p (Converter.read old new ko kn h r) ≤
      (new.installation.coreTrial kn).miss (new.installation.coreTape t)
        (new.installation.submitCore kn p) e +
      (old.installation.openedTrial ko).miss (tape new t h) (translate old new d p h) r +
      c.advantage (Converter.compare old new ko t p h r) := by
  unfold Challenge.miss Commitment.advantage probability
  erw [joint_law,prEvent_map,(core_law old new kn t p h r e real).prEvent_eq,prEvent_map,
    (old_law old new d ko t p h r).prEvent_eq,prEvent_map,binding_law,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl))
  refine prEvent_mono _ _ _ fun z miss => ?_
  let x := p z.1 z.2.1
  let y := translate old new d p h (previous old new h z) (seedTape old new h z)
  have pass : new.installation.verify (kn x.1.1) z.1 x.1 x.2 := miss.1
  by_cases core : succeeds (coreRelation new.auth (kn x.1.1) z.1.1 (coreInput x.1 x.2.1))
      (localAnswer old new h z)
  · obtain ⟨v,found,cv⟩ := core
    have check : old.installation.verify (ko y.1.1) (previous old new h z) y.1 y.2 := by
      have preserved := ok z.2.2.2.1 z.1.2.1 z.1.1 x.1.1 x.1.2 x.2.1 x.2.2.1 v
        pass.1 pass.2.1 cv
      rw [← found] at preserved
      exact ⟨preserved.1,preserved.2,pass.2.2⟩
    by_cases earlier : succeeds (opens (ko y.1.1) z.1.1 y.1 y.2.1) z.2.2.2.2
    · obtain ⟨w,returned,hw⟩ := earlier
      have res := retained old new ko kn z.1.1 x.1 x.2.1 y.1.1 v w cv hw
      erw [← found,← returned] at res
      exact Or.inr (res.resolve_left miss.2)
    · exact Or.inl (Or.inr ⟨check,earlier⟩)
  · exact Or.inl (Or.inl ⟨⟨pass.1.1,pass.2.1⟩,core⟩)

theorem recover (a : (new.installation.coreTrial kn).Rules)
    (b : (old.installation.openedTrial ko).Rules) (binding : c.Client → Prop)
    (permit : (new.installation.openedTrial kn).Reader T → Prop) (C E B : Cost)
    (ok : preserves old new d ko kn) (first : (new.installation.coreTrial kn).Knowledge a C)
    (earlier : (old.installation.openedTrial ko).Knowledge b E) (safe : c.Binding binding B)
    (cl : closed old new d ko kn t p a b binding permit) :
    ∃ r, permit r ∧ (new.installation.openedTrial kn).miss t p r ≤ C + E + B := by
  obtain ⟨e,good,le⟩ := first _ _ _ cl.1
  obtain ⟨h,real,write,last⟩ := cl.2 e good
  obtain ⟨r,admitOld,prior⟩ := earlier _ _ _ write
  obtain ⟨admitBind,admitR⟩ := last r admitOld
  exact ⟨_,admitR,(cost old new d ko kn t p h r ok e real).trans
    (add_le_add (add_le_add le prior) (safe _ admitBind))⟩

theorem opening_knowledge_of_prior_reader : Paper.Lem.bridgeKnowledge := by
  intro c L N f ms old new d ko kn a b q binding C E B ok first earlier safe cl T t p allow
  exact recover old new d ko kn t p a b binding _ C E B ok first earlier safe (cl T t p allow)

theorem issued_recovery_of_prior_reader : Paper.Lem.bridgeIssue := by
  intro c L N f ms old new d ko g T cap w a b binding reader client C E B pub ok first earlier safe cl
  obtain ⟨r,admitR,bound⟩ := recover old new d ko g.key (g.marginal w) (g.writer w)
    a b binding _ C E B ok first earlier safe cl
  exact ⟨r,admitR.1,admitR.2,Issuance.unsupported_le_miss g w r pub,
    (Issuance.miss_le_opening_error_add_forgery g w r).trans (add_le_add bound le_rfl)⟩

end CredProofs.Theory.Composition.Bridge

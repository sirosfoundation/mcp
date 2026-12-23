import CredProofs.Paper.Generic.Members
import CredProofs.Paper.Generic.Bridge
import CredProofs.Lemmas.Probability.Independent

/-! §IV.B, IV.E and App. B.B. Choose readers before the common experiment. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Theory.Composition.Members
open OracleComp ENNReal Model Model.Installation Primitives

open Selection Lemmas.Probability.Independent

variable {g : Challenge} {n : Nat} (b : Blocks g n) {T : Type}

abbrev Outputs := (i : Fin n) → Option (b.part i).Witness
abbrev Batch (T : Type) := g.Public × T × Outputs b

def batch (t : Law T) (e : b.Readers T) : Law (Batch b T) := do
  let x ← g.draw
  let v ← t
  return (x,v,← independent n (fun i => (b.project i).read (e i) x v))

def localRun (w : g.Writer T) (i : Fin n) (z : Batch b T) :=
  (((b.project i).split z.1).1, (b.project i).select z.1 (w z.1 z.2.1), z.2.2 i)

theorem one_reader (t : Law T) (w : g.Writer T) (e : b.Readers T) (i : Fin n)
    (h : (b.project i).faithful) :
    (localRun b w i <$> batch b t e) =ᵈ
      (b.part i).run ((b.project i).tape t) ((b.project i).writer w) (e i) := by
  let k := fun z : (b.part i).Public × (b.project i).Other => do
    let v ← t
    let a ← e i z.1 (z.2,v)
    return (z.1,(b.project i).writer w z.1 (z.2,v),a)
  have he := (show ((b.project i).split <$> g.draw) =ᵈ _ from h.1).bind_left k
  refine EvalDistEq.trans ?_ (he.trans ?_)
  · simp only [batch,map_bind,map_pure,bind_map_left]
    refine EvalDistEq.bind_congr_of_support _ fun x hx => ?_
    refine EvalDistEq.bind_right t fun v => ?_
    have one := (coordinate_law (fun j => (b.project j).read (e j) x v) i).bind_left
      (fun a => pure (((b.project i).split x).1,(b.project i).select x (w x v),a))
    simp only [bind_map_left,Selection.Projection.read] at one
    simp only [Selection.Projection.writer,h.2 x hx]
    exact one
  · simp only [k,Challenge.run,Selection.Projection.tape,bind_assoc,pure_bind]
    exact EvalDistEq.rfl

theorem batch_support (t : Law T) (e : b.Readers T) (z : Batch b T)
    (hz : z ∈ support (batch b t e)) : possible g.draw z.1 := by
  rw [batch,mem_support_bind_iff] at hz
  obtain ⟨x,hx,hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨v,_,hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨a,_,hz⟩ := hz
  rw [eq_of_mem_support_pure _ hz]
  exact hx

theorem joint_bound (ok : b.wired) (t : Law T) (w : g.Writer T) (e : b.Readers T) :
    g.miss t w (b.joint e) ≤ ∑ i, (b.part i).miss ((b.project i).tape t)
      ((b.project i).writer w) (e i) := by
  let out := fun z : Batch b T => (z.1,w z.1 z.2.1,b.assemble z.2.2)
  let bad := fun i (z : Batch b T) =>
    let r := localRun b w i z
    (b.part i).accepts r.1 r.2.1 ∧ ¬ succeeds ((b.part i).valid r.1 r.2.1) r.2.2
  have eq : g.run t w (b.joint e) = out <$> batch b t e := by
    simp only [Challenge.run,Blocks.joint,out,batch,map_eq_bind_pure_comp,Function.comp_def,
      bind_assoc,pure_bind]
  unfold Challenge.miss probability
  rw [eq,prEvent_map]
  refine (prEvent_mono_of_support _ _ (fun z => ∃ i, bad i z) ?_).trans
    ((prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  · intro z hz miss
    by_contra! h
    obtain ⟨pass,assemble⟩ := ok.2 z.1 (batch_support b t e z hz) _ miss.1
    apply miss.2
    apply assemble
    intro i
    exact by_contradiction fun fail => h i ⟨pass i,fail⟩
  · rw [← (one_reader b t w e i (ok.1 i)).prEvent_eq,prEvent_map]

theorem exists_joint_reader_of_member_readers (q : g.Rules) (δ : Fin n → Cost)
    (hs : b.qualifies q δ) (t : Law T) (w : g.Writer T) (allowed : q.writer T t w) :
    ∃ r, q.reader T t w r ∧ g.miss t w r ≤ ∑ i, δ i := by
  obtain ⟨ok,rules,closes,each⟩ := hs
  obtain ⟨writers,readers⟩ := closes T t w allowed
  choose e he bound using fun i => each i _ _ _ (writers i)
  exact ⟨b.joint e,readers e he,(joint_bound b ok t w e).trans
    (Finset.sum_le_sum fun i _ => bound i)⟩

theorem knowledge_le_sum_of_qualified_blocks : Paper.Lem.selection := by
  intro g n b q δ hs T t w allowed
  exact exists_joint_reader_of_member_readers b q δ hs t w allowed

theorem gather_all {n : Nat} {X : Fin n → Type} (x : ∀ i, X i) :
    gather n (fun i => some (x i)) = some x := by
  induction n with
  | zero =>
    rw [gather]
    exact congrArg some (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [gather]
    simp only [ih]
    exact congrArg some (funext fun i => by cases i using Fin.cases <;> rfl)

/-- App. B.B. The submitted parameter is the one on the auxiliary tape
    because the suite check requires this equality. Local acceptance alone
    does not identify it with the honestly sampled parameter. -/
theorem submitted_parameter_eq_tape_of_family_accepts {c : Commitment} {N L : Nat}
    (f : Family c L N) (ms : f.Members) (i : Fin f.count)
    (x : c.Parameter × f.Parameters ms) (z : c.Parameter × f.Input × f.Answers ms)
    (pass : (f.game ms).accepts x z) :
    ((f.occurrence ms i).select x z).1 = ((f.occurrence ms i).split x).2.1 :=
  pass.1

theorem member_blocks_wired : Paper.Lem.wiring := by
  intro c L N f ms
  constructor
  · intro i
    constructor
    · simp only [sameLaw,Family.blocks,Family.occurrence,Family.game,Family.memberGame,
        Family.setup,Family.others,map_bind,map_pure,bind_assoc,pure_bind]
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap c.setup (ms i).setup
        (fun u y => do return (y,u,← f.others ms i)))
      refine EvalDistEq.bind_right c.setup fun u => ?_
      have e := (split_coord (fun j => (ms j).setup) i).map
        (fun z => (z.1,u,z.2))
      simpa only [Family.others,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] using e
    · intro x _
      refine Prod.ext rfl ?_
      funext j
      by_cases h : j = i
      · subst j
        simp [Family.blocks,Family.occurrence,Family.insert]
      · simp [Family.blocks,Family.occurrence,Family.insert,h]
  · intro h _ z pass
    constructor
    · intro i
      have eq : z.1 = h.1 := submitted_parameter_eq_tape_of_family_accepts f ms i h z pass
      refine ⟨(pass.2.1.2.2.2 i).2,?_⟩
      change (ms i).accepts () (h.2 i) z.1 _ _
      erw [eq]
      exact pass.2.2 i
    · intro outs ok
      choose v hv holds using ok
      have eq : outs = fun i => some (v i) := funext hv
      refine ⟨v,eq ▸ gather_all v,?_⟩
      intro i
      have he : z.1 = h.1 := submitted_parameter_eq_tape_of_family_accepts f ms i h z pass
      change f.localRelation h.1 i (f.project z.2.1.1 z.2.1.2 i) (v i)
      erw [← he]
      exact holds i

theorem family_knowledge_of_member_knowledge : Paper.Lem.members := by
  intro c L N f ms q rules δ close each
  exact knowledge_le_sum_of_qualified_blocks _ (f.blocks ms) q δ
    ⟨member_blocks_wired f ms,rules,close,each⟩

end CredProofs.Theory.Composition.Members

import CredProofs.Paper.Generic.Composition
import CredProofs.Theory.Composition.Openings
import CredProofs.Theory.Composition.Projection

/-! §IV.B. One original trial, two projections and one binding client. -/
namespace CredProofs.Theory.Composition.Knowledge
open OracleComp ENNReal Model Model.Installation Primitives

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (s : Installation f a) (key : I → a.Key)
  {T : Type} (t : Law T) (p : s.Writer T) (e : s.Readers T)

abbrev Trace (T : Type) := s.Parameters × T × Option (CoreWitness c a N) × Option f.Witness

def trace : Law (Trace s T) := do
  let h ← s.setup
  let v ← t
  return (h,v,← s.readBoth e h v)

def left (z : Trace s T) :=
  (z.1.2.1,s.submitCore key p z.1.2.1 (z.1.1,z.1.2.2,z.2.1),z.2.2.1)

def right (z : Trace s T) :=
  ((z.1.1,z.1.2.2),s.projectFamily p (z.1.1,z.1.2.2) (z.1.2.1,z.2.1),z.2.2.2)

noncomputable def candidate (z : Trace s T) :=
  (z.1.1,firstConflict (p z.1 z.2.1).1.2 z.2.2)

def output (z : Trace s T) := (z.1,p z.1 z.2.1,combine z.2.2)

theorem trace_map {R : Type} (obs : Trace s T → R) :
    obs <$> trace s t e = (do
      let h ← s.setup
      let v ← t
      let r ← s.readBoth e h v
      return obs (h,v,r)) := by
  simp only [trace,map_bind,map_pure]

theorem marginals :
    (s.coreTrial key).run (s.coreTape t) (s.submitCore key p) e.core =ᵈ
      left s key p <$> trace s t e ∧
    (f.game s.members).run (s.familyTape t) (s.projectFamily p) e.family =ᵈ
      right s p <$> trace s t e := by
  obtain ⟨hl,hr⟩ := Projection.projected_readers_same_law s key t p e
  erw [trace_map,trace_map]
  exact ⟨hl,hr⟩

theorem candidate_law :
    (do let u ← c.setup; return (u, ← s.bindingClient t p e u)) =
      candidate s p <$> trace s t e := by
  simp only [trace,setup,bindingClient,candidate,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,pure_bind]

theorem output_law :
    (s.openedTrial key).run t p (s.joint key e) = output s p <$> trace s t e := by
  simp only [Challenge.run,openedTrial,joint,trace,output,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,pure_bind]

theorem joint_miss_le_core_miss_add_family_miss_add_conflict :
    (s.openedTrial key).miss t p (s.joint key e) ≤
      (s.coreTrial key).miss (s.coreTape t) (s.submitCore key p) e.core +
      (f.game s.members).miss (s.familyTape t) (s.projectFamily p) e.family +
      c.advantage (s.bindingClient t p e) := by
  obtain ⟨hl,hr⟩ := marginals s key t p e
  unfold Challenge.miss Commitment.advantage probability
  erw [output_law,prEvent_map,hl.prEvent_eq,prEvent_map,hr.prEvent_eq,prEvent_map,
      candidate_law,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl))
  refine prEvent_mono _ _ _ fun z miss => ?_
  have auth := miss.1
  have hc : (s.coreTrial key).accepts (left s key p z).1 (left s key p z).2.1 :=
    ⟨auth.1.1,auth.2.1⟩
  have hf : (f.game s.members).accepts (right s p z).1 (right s p z).2.1 :=
    ⟨rfl,auth.1.2.1,auth.2.2⟩
  by_cases core : succeeds ((s.coreTrial key).valid (left s key p z).1 (left s key p z).2.1) z.2.2.1
  · by_cases family : succeeds ((f.game s.members).valid (right s p z).1 (right s p z).2.1) z.2.2.2
    · obtain ⟨v,hv,ok⟩ := core
      obtain ⟨ws,hw,sat⟩ := family
      have eq : z.2.2 = (some v,some ws) := Prod.ext hv hw
      have joined := (Openings.opens_or_conflict_of_local_relations
        (key (p z.1 z.2.1).1.1) z.1.1 (p z.1 z.2.1).1 (p z.1 z.2.1).2.1 v ws ok sat).2
      erw [← eq] at joined
      exact Or.inr (joined.resolve_left miss.2)
    · exact Or.inl (Or.inr ⟨hf,family⟩)
  · exact Or.inl (Or.inl ⟨hc,core⟩)

theorem ordinary_error_le_opening_error :
    (s.trial key).miss t p (s.ordinary key e) ≤
      (s.openedTrial key).miss t p (s.joint key e) := by
  have eq : (s.trial key).run t p (s.ordinary key e) =
      (fun z => (z.1,z.2.1,z.2.2.map Prod.fst)) <$> (s.openedTrial key).run t p (s.joint key e) := by
    simp only [trial,openedTrial,Challenge.run,ordinary,joint,map_eq_bind_pure_comp,
      Function.comp_def,bind_assoc,pure_bind]
  unfold Challenge.miss probability
  erw [eq,prEvent_map]
  refine prEvent_mono _ _ _ fun z miss => ⟨miss.1,?_⟩
  rintro ⟨r,eqr,ok⟩
  apply miss.2
  exact ⟨r.1,congrArg (Option.map Prod.fst) eqr,ok.1⟩

theorem exists_opening_reader_of_local_closure (b : s.Classes key) (C F B : Cost)
    (eligible : s.Readers T → Prop) (q : s.qualified key b C F B)
    (h : s.closes key b t p eligible) :
    ∃ r, eligible r ∧ (s.openedTrial key).miss t p (s.joint key r) ≤ C + F + B := by
  obtain ⟨core,ic,bc⟩ := q.1 _ _ _ h.1.1
  obtain ⟨family,ifam,bf⟩ := q.2.1 _ _ _ h.1.2
  let r : s.Readers T := ⟨core,family⟩
  obtain ⟨good,admitC⟩ := h.2 r ⟨ic,ifam⟩
  exact ⟨r,good,(joint_miss_le_core_miss_add_family_miss_add_conflict s key t p r).trans
    (add_le_add (add_le_add bc bf) (q.2.2 _ admitC))⟩

theorem ordinary_at (b : s.Classes key) (rules : (s.trial key).Rules) (C F B : Cost)
    (q : s.qualified key b C F B)
    (cl : ∀ (T : Type) (t : Law T) (p : s.Writer T), rules.writer T t p →
      s.closes key b t p (fun e => rules.reader T t p (s.ordinary key e))) :
    (s.trial key).Knowledge rules (C+F+B) := by
  intro T t p allowed
  obtain ⟨r,ok,bound⟩ := exists_opening_reader_of_local_closure s key t p b C F B _ q
    (cl _ _ _ allowed)
  exact ⟨s.ordinary key r,ok,(ordinary_error_le_opening_error s key t p r).trans bound⟩

theorem opening_error_le_core_add_family_add_bind : Paper.Th.openings := by
  intro c I L N f a s key n clients program head rest bind q cl T t p allowed
  obtain ⟨r,ok,bound⟩ := exists_opening_reader_of_local_closure s key t p _ _ _ _ _ q
    (cl _ _ _ allowed)
  exact ⟨s.joint key r,ok,bound⟩

theorem knowledge_le_core_add_family_add_bind : Paper.Th.knowledge := by
  intro c I L N f a s key n clients program head rest bind q cl
  exact ordinary_at s key _ _ _ _ _ q cl

end CredProofs.Theory.Composition.Knowledge

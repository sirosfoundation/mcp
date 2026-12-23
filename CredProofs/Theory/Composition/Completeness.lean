import CredProofs.Paper.Generic.Composition
import CredProofs.Paper.Generic.Members
import CredProofs.Paper.Generic.Independent
import CredProofs.Theory.Composition.Openings
import CredProofs.Lemmas.Probability.Bind
import CredProofs.Lemmas.Probability.Independent

/-! §IV.A. The first failing stage is scored in the original experiment. -/
namespace CredProofs.Theory.Composition.Completeness
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.Bind Lemmas.Probability.Independent

private theorem initial (h : Honest) (E : h.Prepared → Prop) :
    probability h.run (fun z => E z.1) = probability h.prepare E := by
  have law : Prod.fst <$> h.run =ᵈ h.prepare := by
    simp only [Honest.run,map_bind,map_pure]
    apply EvalDistEq.trans _ (show (h.prepare >>= pure) =ᵈ h.prepare by rw [bind_pure])
    refine EvalDistEq.bind_right h.prepare fun p => ?_
    exact (EvalDistEq.bind_right (h.head p) fun v =>
      EvalDistEq.bind_const (h.rest p v) (pure p)).trans (EvalDistEq.bind_const _ _)
  simpa only [probability,prEvent_map] using law.prEvent_eq E

/-- §IV.A. The first failure events already include all preceding successes. -/
theorem failure_le_prep_add_core_add_family : Paper.Th.complete := by
  intro h prep head rest r
  let first := fun z : h.Prepared × h.AfterCore × h.Result => ¬ h.prepared z.1
  let second := fun z : h.Prepared × h.AfterCore × h.Result =>
    h.prepared z.1 ∧ ¬ h.headOK z.1 z.2.1
  let third := fun z : h.Prepared × h.AfterCore × h.Result =>
    h.prepared z.1 ∧ h.headOK z.1 z.2.1 ∧ ¬ h.restOK z.1 z.2.1 z.2.2
  have a : probability h.run first ≤ prep := (initial h (fun p => ¬ h.prepared p)).trans_le r.1
  have b : probability h.run second ≤ head :=
    r.2.1.trans ((mul_le_mul' le_rfl (prEvent_le_one _)).trans (mul_one _).le)
  have c : probability h.run third ≤ rest :=
    r.2.2.1.trans ((mul_le_mul' le_rfl (prEvent_le_one _)).trans (mul_one _).le)
  unfold Honest.failure
  refine (prob_mono h.run (F := fun z => (first z ∨ second z) ∨ third z) ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add a b)) c))
  rintro ⟨p,v,y⟩ hz fail
  unfold Honest.run possible at hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨p',hp,hz⟩ := hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨v',hv,hz⟩ := hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨y',hy,hz⟩ := hz
  have eq := eq_of_mem_support_pure _ hz
  cases eq
  by_cases ready : h.prepared p
  · by_cases pass : h.headOK p v
    · exact .inr ⟨ready,pass,fun hr => fail (r.2.2.2 p hp ready v hv pass y hy hr)⟩
    · exact .inl (.inr ⟨ready,pass⟩)
  · exact .inl (.inl ready)

private theorem always_one {X : Type} (x : Law X) :
    Pr{let _ ← x}[True] = 1 := by
  rw [← not_false_eq_true,prEvent_not_eq_one_sub,prEvent_false,tsub_zero]

/-- §IV.A. Pointwise component bounds suffice by averaging on each prefix.
    The two product inequalities do not require dividing by the chance of success. -/
theorem requirements_of_pointwise (h : Honest) (prep head rest : Cost)
    (start : probability h.prepare (fun p => ¬ h.prepared p) ≤ prep)
    (step : ∀ p, possible h.prepare p → h.prepared p →
      probability (h.head p) (fun v => ¬ h.headOK p v) ≤ head ∧
      ∀ v, possible (h.head p) v → h.headOK p v →
        probability (h.rest p v) (fun r => ¬ h.restOK p v r) ≤ rest ∧
        ∀ r, possible (h.rest p v) r → h.restOK p v r → h.releasedAndAccepted p v r) :
    h.requirements prep head rest := by
  refine ⟨start,?_,?_,fun p hp a v hv b => ((step p hp a).2 v hv b).2⟩
  · rw [mul_comm,← initial h h.prepared]
    unfold probability Honest.run
    refine factor h.prepare _ _ _ head fun p hp => ?_
    let tail : Law (h.Prepared × h.AfterCore × h.Result) := do
      let v ← h.head p
      return (p,v,← h.rest p v)
    have dropped (E : h.Prepared → h.AfterCore → Prop) :
        Pr{let z ← tail}[E z.1 z.2.1] = Pr{let v ← h.head p}[E p v] := by
      have same : (fun z => (z.1,z.2.1)) <$> tail =ᵈ (fun v => (p,v)) <$> h.head p := by
        simp only [tail,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
        exact EvalDistEq.bind_right _ fun v => EvalDistEq.bind_const _ _
      simpa only [prEvent_map] using same.prEvent_eq (fun z => E z.1 z.2)
    rw [dropped (fun p v => h.prepared p ∧ ¬ h.headOK p v),dropped (fun p _ => h.prepared p)]
    by_cases ok : h.prepared p
    · simp only [ok,true_and,always_one,one_mul]
      exact (step p hp ok).1
    · simp only [ok,false_and,prEvent_false,zero_mul,le_refl]
  · rw [mul_comm]
    unfold probability Honest.run
    refine factor h.prepare _ _ _ rest fun p hp => ?_
    refine factor (h.head p) _ _ _ rest fun v hv => ?_
    have e : (do let y ← h.rest p v; pure (p,v,y)) = (fun y => (p,v,y)) <$> h.rest p v := by
      simp only [map_eq_bind_pure_comp, Function.comp_def]
    rw [e,prEvent_map,prEvent_map]
    by_cases a : h.prepared p
    · by_cases b : h.headOK p v
      · simp only [a,b,true_and,always_one,one_mul]
        exact ((step p hp a).2 v hv b).1
      · simp only [b,false_and,and_false,prEvent_false,zero_mul,le_refl]
    · simp only [a,false_and,prEvent_false,zero_mul,le_refl]

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L}

theorem real_view_same_law_as_prepared_view (s : Installation f a)
    (x : Statement f I) (w : Witness f a) : s.real x w =ᵈ s.preparedView x w := by
  simp only [real,setup,present,atTape,preparedView,System.real,Family.view,
    bind_assoc,pure_bind]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  exact staged_law s.core.setup (f.setup s.members) (c.tape N)
    (fun h ρ => s.core.prove h u (coreInput x (commitments u x.2 w.messages ρ)) (coreWitness w ρ))
    (fun g ρ => f.present s.members g u (x.2,commitments u x.2 w.messages ρ)
      (familyWitness x.2 w ρ))
    (fun h g ρ b y => ((u,h,g),commitments u x.2 w.messages ρ,b,y))

theorem staged_failure_eq_and_le_of_requirements : Paper.Lem.stages := by
  intro c I L N f a s k x w _
  have law := (real_view_same_law_as_prepared_view s x w).prEvent_eq
    (fun z => ¬ s.verify k z.1 x z.2)
  have h : (s.stages k x w).failure = s.failure k x w := by
    unfold Honest.failure Installation.failure probability
    rw [law]
    let d := s.stages k x w
    let out : d.Prepared × d.AfterCore × d.Result → s.View :=
      fun z => ((z.1.1,z.2.1.1,z.2.2.1),z.1.2.1,z.2.1.2,z.2.2.2)
    have hv : out <$> d.run = s.preparedView x w := by
      simp only [out,d,Honest.run,stages,preparedView,map_eq_bind_pure_comp,Function.comp_def,
        bind_assoc,pure_bind]
    rw [← hv,prEvent_map]
    rfl
  refine ⟨h,fun C F r => ?_⟩
  rw [← h]
  simpa only [zero_add] using failure_le_prep_add_core_add_family _ _ _ _ r

theorem requirements_of_component_completeness : Paper.Lem.completeProjection := by
  intro c I L N f a s k x w C F ok head rest
  apply requirements_of_pointwise
  · apply le_of_eq
    apply prEvent_eq_zero_of_forall_mem_support
    intro p hp
    change p ∈ support (do
      let u ← c.setup
      let ρ ← c.tape N
      return (u,commitments u x.2 w.messages ρ,ρ)) at hp
    erw [mem_support_bind_iff] at hp
    obtain ⟨u,_hu,hp⟩ := hp
    erw [mem_support_bind_iff] at hp
    obtain ⟨ρ,_,hp⟩ := hp
    have ep := eq_of_mem_support_pure _ hp
    subst p
    exact not_not.mpr (Openings.local_relations_of_eligible s k x w ok u ρ)
  · intro p hp ready
    unfold possible at hp
    change p ∈ support (do
      let u ← c.setup
      let ρ ← c.tape N
      return (u,commitments u x.2 w.messages ρ,ρ)) at hp
    erw [mem_support_bind_iff] at hp
    obtain ⟨u,_hu,hp⟩ := hp
    erw [mem_support_bind_iff] at hp
    obtain ⟨ρ,_,hp⟩ := hp
    have ep := eq_of_mem_support_pure _ hp
    subst p
    refine ⟨head k u _ _ _hu ok.1.1 ready.1,fun v _ hv => ?_⟩
    exact ⟨rest u _ _ _hu ok.1.2.1 ready.2,fun r _ hr => ⟨ok.1,hv,hr⟩⟩

theorem family_failure_le_sum_of_member_bounds : Paper.Lem.memberComplete := by
  intro c I L N f a s δ each u x w hu _ ok
  have law := unzipped (fun i => (s.members i).setup)
    (fun i h => (s.members i).prove h u (f.project x.1 x.2 i) (w i))
  unfold probability
  change Pr{let z ← (do
      let h ← independent f.count fun i => (s.members i).setup
      return (h, ← independent f.count fun i =>
        (s.members i).prove (h i) u (f.project x.1 x.2 i) (w i)))}[
      ¬ f.verify s.members z.1 u x z.2] ≤ _
  rw [law.prEvent_eq,prEvent_map]
  simp only [Family.verify,not_forall]
  exact prob_exists_bad_le_sum
    (fun i => (s.members i).real u (f.project x.1 x.2 i) (w i))
    (fun i z => ¬ (s.members i).accepts () z.1 u (f.project x.1 x.2 i) z.2)
    δ (fun i => each i u _ _ hu (ok i))

theorem reliable_zero_of_perfect_components : Paper.Lem.perfect := by
  intro c I L N f a s head rest k x w ok
  have hc : s.coreComplete 0 := fun k u x v hu hk hv => (head k u x v hu hk hv).le
  have hf : s.familyComplete 0 := by
    simpa only [Finset.sum_const_zero] using family_failure_le_sum_of_member_bounds s
      (fun _ => 0) (fun i u x v hu hv => (rest i u x v hu hv).le)
  simpa only [zero_add] using (staged_failure_eq_and_le_of_requirements s k x w ok).2 0 0
    (requirements_of_component_completeness s k x w 0 0 ok hc hf)

end CredProofs.Theory.Composition.Completeness

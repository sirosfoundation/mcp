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

theorem failure_le_prep_add_core_add_family : Paper.Th.complete := by
  intro h prep head rest r
  unfold Honest.failure Honest.run probability
  rw [add_assoc]
  refine (prob_bind_le_bad_add h.prepare _ (fun p => ¬ h.prepared p) _ (head + rest) ?_).trans
    (add_le_add r.1 le_rfl)
  intro p hp hp'
  obtain ⟨hhead,hr⟩ := r.2 p hp (not_not.mp hp')
  refine (prob_bind_le_bad_add (h.head p) _ (fun v => ¬ h.headOK p v) _ rest ?_).trans
    (add_le_add hhead le_rfl)
  intro v hv hv'
  obtain ⟨bound,ok⟩ := hr v hv (not_not.mp hv')
  have he : (do let y ← h.rest p v; pure (p,v,y)) =
      (fun y => (p,v,y)) <$> h.rest p v := by
    simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [he,prEvent_map]
  exact (prEvent_mono_of_support _ _ (fun y => ¬ h.restOK p v y)
    (fun y hy no yes => no (ok y hy yes))).trans bound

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
  constructor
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

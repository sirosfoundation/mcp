import CredProofs.Theory.Append.Honest
import CredProofs.Theory.Composition.Attachment
import CredProofs.Theory.Composition.Privacy

/- Review companion for CR-10 at 97d6d51d.
   Proofs adapted from Theory/Append/Consequences.lean and
   Theory/Composition/{Privacy,Corollaries,Completeness}.lean.
   No changes to the verified sources or to the sealed statements.
   The honest member bounds below are only on inputs obtained by projecting
   a well-formed request and the same vector of public commitments.
   The direct composition checks also restrict the core input to projections
   of aligned statements. This supplement concerns honest inputs only. -/
namespace CredProofs.Theory.Review
open OracleComp Model Model.Installation Primitives CredProofs.Theory.Append
open Lemmas.Probability.Distance Lemmas.Probability.Independent Composition.Attachment

/-- Strengthen the local domain test using a property of all actual preparations.
    The programs, views and verification checks are unchanged. -/
def restrictTo {e : Edit} (z : Added e) (P : z.X → Prop) : Added e :=
  {z with valid := fun u x w => P x ∧ z.valid u x w}

theorem restrictWired {e : Edit} (z : Added e) (P : z.X → Prop) (wire : z.wired)
    (all : ∀ t, P (z.input t).2.1) : (restrictTo z P).wired := by
  refine ⟨wire.1,?_⟩
  intro t ht
  obtain ⟨ok,h,law,seen⟩ := wire.2 t ht
  exact ⟨ok,⟨all t,h⟩,law,seen⟩

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)

/-- The completeness transfer uses only an old failure bound and the new local
failure bound. Neither dummy field of the edit is used for simulation. -/
theorem reliableOnRequests (F δ : Cost) (hf : F ≤ 1) (hd : δ ≤ 1) (old : s.Reliable F)
    (extra : ∀ u (q : d.family.Request) C v, possible c.setup u → d.family.WellFormed q →
      let X := (d.atRequest q).question (d.prior q) C
      d.native.localRelation u (0 : Fin 1) X v → d.system.failure () u X v ≤ δ) :
    (d.install s).Reliable (F + (1 - F) * δ) := by
  intro k x w ok
  let y := (x.1,d.prior x.2)
  let p := d.atRequest x.2
  let b : s.Simulator := ⟨s.setup,fun h z => s.present h z (d.before w)⟩
  let l : d.system.Simulator := ⟨d.system.setup,fun _ _ _ => pure none⟩
  let e := p.edit s k y (d.before w) b (w.auxiliary 0) l
  let z := p.added s k y (d.before w) b (w.auxiliary 0) l
  obtain ⟨prev,added,iff,real,_⟩ := Honest.appendHonestCorrespondence d s k x w b l ok
  obtain ⟨covered,wire,display,_⟩ := attachment_preserves_retained_laws s k y
    (d.before w) b p (w.auxiliary 0) l prev added
  let P : z.X → Prop := fun X => ∃ C, X = p.question y.2 C
  have wire' := restrictWired z P wire (fun t => ⟨commitments t.1 y.2 (d.before w).messages t.2,rfl⟩)
  have localBound : (restrictTo z P).complete δ := by
    intro u i v hu hv
    obtain ⟨⟨C,rfl⟩,valid⟩ := hv
    exact extra u x.2 C v hu ok.1.2.1 valid
  have bound := (failure_le_old_add_survival_mul_extra e (restrictTo z P) F δ hf hd covered
    (old k y _ prev) wire' localBound).2
  have law : (d.install s).real x w =ᵈ d.joinView s <$> e.extended :=
    (show _ =ᵈ _ from real).trans ((show _ =ᵈ _ from display).symm.map _)
  refine le_trans (le_of_eq ?_) bound
  unfold Installation.failure Edit.failure probability
  erw [law.prEvent_eq,prEvent_map]
  exact prEvent_congr _ _ _ fun v => not_congr (iff v)

/-- One admissible public simulator for every eligible input, with no
credential argument and no privacy assumption on the retained predicates. -/
theorem accurateOnRequests (permit : (d.install s).Simulator → Prop)
    (b : s.Simulator) (l : d.system.Simulator) (ε δ : Cost)
    (eligible : permit (d.simulator s b l)) (old : s.Accurate b ε)
    (extra : ∀ u (q : d.family.Request) C v, possible c.setup u → d.family.WellFormed q →
      let X := (d.atRequest q).question (d.prior q) C
      d.native.localRelation u (0 : Fin 1) X v →
      distance (d.system.real u X v) (d.system.simulated l u X) ≤ δ) :
    ∃ B, permit B ∧ (d.install s).Accurate B (ε + δ) := by
  refine ⟨d.simulator s b l,eligible,?_⟩
  intro k x w ok
  let y := (x.1,d.prior x.2)
  let p := d.atRequest x.2
  let e := p.edit s k y (d.before w) b (w.auxiliary 0) l
  let z := p.added s k y (d.before w) b (w.auxiliary 0) l
  obtain ⟨prev,added,_,real,sim⟩ := Honest.appendHonestCorrespondence d s k x w b l ok
  obtain ⟨covered,wire,display,append⟩ := attachment_preserves_retained_laws s k y
    (d.before w) b p (w.auxiliary 0) l prev added
  have law : (d.install s).real x w =ᵈ d.joinView s <$> e.extended :=
    (show _ =ᵈ _ from real).trans ((show _ =ᵈ _ from display).symm.map _)
  have tail : sameLaw (p.simulate s y b l) ((e.drop <$> e.simulated) >>= e.rebuild) := by
    change sameLaw _ ((id <$> e.simulated) >>= e.rebuild)
    rw [id_map]
    exact append
  let P : z.X → Prop := fun X => ∃ C, X = p.question y.2 C
  have wire' := restrictWired z P wire (fun t => ⟨commitments t.1 y.2 (d.before w).messages t.2,rfl⟩)
  have localBound : (restrictTo z P).accurate δ := by
    intro u i v hu hv
    obtain ⟨⟨C,rfl⟩,valid⟩ := hv
    exact extra u x.2 C v hu ok.1.2.1 valid
  obtain ⟨_,_,_,bound⟩ := exists_admissible_simulator_for_extension e (restrictTo z P) (p.simulate s y b l)
    (fun k => k = fun x => e.rebuild (e.drop x)) ε δ covered.1 (old k y _ prev) wire'
    localBound tail rfl
  exact (distance_congr law sim).trans_le ((distance_map _ _ _).trans bound)

/-- §IV-D with the same scope on the individual predicate inputs. -/
theorem suiteOnRequests (f : Family c L N) (ms : f.Members)
    (sim : (i : Fin f.count) → (ms i).Simulator) (δ : Fin f.count → Cost)
    (h : ∀ i u (q : f.Request) C w, possible c.setup u → f.WellFormed q →
      f.localRelation u i (f.project q C i) w →
      distance ((ms i).real u (f.project q C i) w)
        ((ms i).simulated (sim i) u (f.project q C i)) ≤ δ i) :
    ∀ u (x : f.Input) v, possible c.setup u → f.WellFormed x.1 → f.relation u x v →
      distance (f.view ms u x v) (f.simulation ms (f.byMember ms sim) u x) ≤ ∑ i, δ i := by
  intro u x v hu wf valid
  let observed (z : ∀ i, (ms i).View) := (fun i => (z i).1,fun i => (z i).2)
  let p := fun i => (ms i).real u (f.project x.1 x.2 i) (v i)
  let q := fun i => (ms i).simulated (sim i) u (f.project x.1 x.2 i)
  have realLaw : f.view ms u x v =ᵈ observed <$> independent f.count p :=
    unzipped (fun i => (ms i).setup)
      (fun i h => (ms i).prove h u (f.project x.1 x.2 i) (v i))
  have simLaw : f.simulation ms (f.byMember ms sim) u x =ᵈ observed <$> independent f.count q :=
    unzipped (fun i => (sim i).setup)
      (fun i h => (sim i).run h u (f.project x.1 x.2 i))
  exact (distance_congr realLaw simLaw).trans_le ((distance_map _ _ _).trans
    (distance_independent_le_sum p q δ fun i => h i u x.1 x.2 _ hu wf (valid i)))

open CredProofs.Theory.Composition Composition.Privacy Composition.Completeness Lemmas.Probability.Bind

/-- §IV-D. The core is used only on the projection of an aligned statement. -/
theorem directSuiteOnRequests (dummy : c.Message) (head : s.core.Simulator)
    (rest : f.Simulator s.members) (eligible : s.Simulator → Prop) (δ ε : Cost)
    (hide : c.PublicHiding)
    (hc : ∀ k u (x : Statement f I) C v, possible c.setup u → s.aligned k x →
      coreRelation a k u (coreInput x C) v →
      distance (s.core.real u (coreInput x C) v) (s.core.simulated head u (coreInput x C)) ≤ δ)
    (hf : s.familyPrivate rest ε) (admitSim : eligible (s.dummy dummy head rest)) :
    ∃ b, eligible b ∧ s.honestSetup b ∧ s.Accurate b (δ + ε) := by
  refine ⟨_,admitSim,setup_correct s dummy head rest,?_⟩
  have run := independent_view_factorization s
  intro k x w ok
  apply (distance_congr (run k x w ok) (dummy_on_actual_vector s dummy head rest x w hide)).trans_le
  refine distance_bind_le_on_support c.setup _ _ fun u hu => ?_
  refine distance_bind_le_on_support (c.tape N) _ _ fun ρ _ => ?_
  obtain ⟨core,others⟩ := Openings.local_relations_of_eligible s k x w ok u ρ
  have H := hc k u x _ _ hu ok.1 core
  have F := hf u _ _ hu ok.1.2.1 others
  refine distance_bind_le_add_of_uniform_bound _ _ _ _ H fun h => ?_
  let C := commitments u x.2 w.messages ρ
  let display := fun r : f.Parameters s.members × f.Answers s.members =>
    ((u,h.1,r.1),C,h.2,r.2)
  simpa only [map_eq_bind_pure_comp,Function.comp_def] using
    (distance_map display _ _).trans F

/-- §IV-D. The member-wise version still has no perfect completeness premise. -/
theorem directOnRequests (dummy : c.Message)
    (head : s.core.Simulator) (sim : (i : Fin f.count) → (s.members i).Simulator)
    (eligible : s.Simulator → Prop) (E : Cost) (δ : Fin f.count → Cost)
    (hide : c.PublicHiding)
    (core : ∀ k u (x : Statement f I) C v, possible c.setup u → s.aligned k x →
      coreRelation a k u (coreInput x C) v →
      distance (s.core.real u (coreInput x C) v) (s.core.simulated head u (coreInput x C)) ≤ E)
    (members : ∀ i u (q : f.Request) C w, possible c.setup u → f.WellFormed q →
      f.localRelation u i (f.project q C i) w →
      distance ((s.members i).real u (f.project q C i) w)
        ((s.members i).simulated (sim i) u (f.project q C i)) ≤ δ i)
    (admitSim : eligible (s.dummy dummy head (f.byMember s.members sim))) :
    ∃ b, eligible b ∧ s.honestSetup b ∧ s.Accurate b (E + ∑ i, δ i) := by
  exact directSuiteOnRequests s dummy head _ eligible E _ hide core
    (suiteOnRequests f s.members sim δ members) admitSim

/-- §IV-A. Analogous honest-input check for the stage premises. -/
theorem stagesOnRequests (k : a.Key) (x : Statement f I) (w : Witness f a) (E F : Cost)
    (ok : s.eligible k x w)
    (head : ∀ k u (x : Statement f I) C v, possible c.setup u → s.aligned k x →
      coreRelation a k u (coreInput x C) v → s.core.failure k u (coreInput x C) v ≤ E)
    (rest : s.familyComplete F) :
    (s.stages k x w).requirements 0 E F := by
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
    refine ⟨head k u x _ _ _hu ok.1 ready.1,fun v _ hv => ?_⟩
    exact ⟨rest u _ _ _hu ok.1.2.1 ready.2,fun r _ hr => ⟨ok.1,hv,hr⟩⟩

/-- §IV-A. Member completeness only at projections of well-formed requests. -/
theorem membersCompleteOnRequests (δ : Fin f.count → Cost)
    (each : ∀ i u (q : f.Request) C w, possible c.setup u → f.WellFormed q →
      f.localRelation u i (f.project q C i) w →
      (s.members i).failure () u (f.project q C i) w ≤ δ i) :
    s.familyComplete (∑ i, δ i) := by
  intro u x w hu wf ok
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
    δ (fun i => each i u x.1 x.2 _ hu wf (ok i))

end CredProofs.Theory.Review

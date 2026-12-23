import CredProofs.Paper.Generic.Composition
import CredProofs.Paper.Generic.Independent
import CredProofs.Paper.Generic.AppendixA
import CredProofs.Theory.Composition.Openings
import CredProofs.Lemmas.Probability.Independent
import CredProofs.Theory.Composition.Completeness

/-! §IV.D. Simulate on real openings before replacing the entire visible commitment vector. -/
namespace CredProofs.Theory.Composition.Privacy
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.Distance Lemmas.Probability.Independent

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L}

theorem independent_view_factorization : Paper.Lem.visibleProjection := by
  intro c I L N f a s k x w _
  exact Completeness.real_view_same_law_as_prepared_view s x w

theorem family_distance_le_sum_of_member_bounds : Paper.Lem.memberPrivacy := by
  intro c L N f ms sim δ h u x v hu _ valid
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
    (distance_independent_le_sum p q δ fun i => h i _ _ _ hu (valid i)))

theorem commit_same_law_as_dummy_of_public_hiding (hide : c.PublicHiding) :
    c.PerfectHiding := by
  intro u hu v d
  refine same_law_at_of_joint_same_law c.setup (fun x => c.commit x v <$> c.fresh)
    (fun x => c.commit x d <$> c.fresh) ?_ u hu
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  exact hide v d

theorem tape_eq_independent (c : Commitment) (n : Nat) :
    c.tape n = independent n (X := fun _ => c.Coin) (fun _ => c.fresh) := by
  unfold Commitment.tape ProbComp.sampleIID
  induction n with
  | zero =>
    simp only [Fin.mOfFn,independent]
  | succ n ih =>
    rw [Fin.mOfFn_succ,independent,ih]
    congr 1

theorem commitments_same_law_as_dummy_vector (hide : c.PublicHiding)
    (u : c.Parameter) (hu : possible c.setup u) (values : Fin N → c.Message) (d : c.Message) :
    ((fun ρ i => c.commit u (values i) (ρ i)) <$> c.tape N) =ᵈ
      ((fun ρ (i : Fin N) => c.commit u d (ρ i)) <$> c.tape N) := by
  rw [tape_eq_independent]
  let p : Fin N → Law c.Coin := fun _ => c.fresh
  let q : Fin N → Law c.Word := fun _ => c.commit u d <$> c.fresh
  exact (map_coords p q (fun i => c.commit u (values i))
    (fun i => commit_same_law_as_dummy_of_public_hiding hide u hu (values i) d)).trans
    (map_coords p q (fun _ => c.commit u d) (fun _ => EvalDistEq.rfl)).symm

variable (s : Installation f a) (d : c.Message) (head : s.core.Simulator)
  (rest : f.Simulator s.members)

def publicProofs (x : Statement f I) (u : c.Parameter) (C : Fin N → c.Word) :
    Law s.View := do
  let h ← s.core.simulated head u (coreInput x C)
  let r ← f.simulation s.members rest u (x.2,C)
  return ((u,h.1,r.1),C,h.2,r.2)

theorem setup_correct : s.honestSetup (s.dummy d head rest) := by
  simp only [honestSetup,dummy,sameLaw,map_bind,map_pure]
  refine EvalDistEq.trans ?_ (show (c.setup >>= pure) =ᵈ c.setup by
    rw [bind_pure])
  refine EvalDistEq.bind_right c.setup fun u => ?_
  exact (EvalDistEq.bind_const head.setup _).trans (EvalDistEq.bind_const rest.setup _)

theorem dummy_law (x : Statement f I) :
    s.simulated (s.dummy d head rest) x =ᵈ (do
      let u ← c.setup
      let ρ ← c.tape N
      publicProofs s head rest x u (fun i => c.commit u d (ρ i))) := by
  simp only [Installation.simulated,dummy,publicProofs,System.simulated,Family.simulation,
    bind_assoc,pure_bind]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  exact staged_law head.setup rest.setup (c.tape N)
    (fun h ρ => head.run h u (coreInput x (fun i => c.commit u d (ρ i))))
    (fun g ρ => rest.run g u (x.2,fun i => c.commit u d (ρ i)))
    (fun h g ρ b y => ((u,h,g),(fun i => c.commit u d (ρ i)),b,y))

theorem dummy_on_actual_vector (x : Statement f I) (w : Witness f a) (hide : c.PublicHiding) :
    s.simulated (s.dummy d head rest) x =ᵈ (do
      let u ← c.setup
      let ρ ← c.tape N
      publicProofs s head rest x u (commitments u x.2 w.messages ρ)) := by
  apply (dummy_law s d head rest x).trans
  refine EvalDistEq.bind_congr_of_support _ fun u hu => ?_
  have h := (commitments_same_law_as_dummy_vector hide u hu
      (w.messages ∘ x.2.positions) d).symm.bind_left (publicProofs s head rest x u)
  rw [bind_map_left,bind_map_left] at h
  exact h

theorem distance_le_core_add_family_of_public_hiding (δ ε : Cost)
    (run : s.independentVisible) (hide : c.PublicHiding)
    (hc : s.corePrivate head δ) (hf : s.familyPrivate rest ε) :
    s.Accurate (s.dummy d head rest) (δ + ε) := by
  intro k x w ok
  apply (distance_congr (run k x w ok) (dummy_on_actual_vector s d head rest x w hide)).trans_le
  refine distance_bind_le_on_support c.setup _ _ fun u hu => ?_
  refine distance_bind_le_on_support (c.tape N) _ _ fun ρ _ => ?_
  obtain ⟨core,others⟩ := Openings.local_relations_of_eligible s k x w ok u ρ
  have H := hc k u _ _ hu ok.1.1 core
  have F := hf u _ _ hu ok.1.2.1 others
  refine distance_bind_le_add_of_uniform_bound _ _ _ _ H fun h => ?_
  let C := commitments u x.2 w.messages ρ
  let display := fun r : f.Parameters s.members × f.Answers s.members =>
    ((u,h.1,r.1),C,h.2,r.2)
  simpa only [map_eq_bind_pure_comp,Function.comp_def] using
    (distance_map display _ _).trans F

theorem exists_honest_simulator_of_local_privacy : Paper.Th.directPrivacy := by
  intro c I L N f a s d head rest admissible δ ε run hide hc hf admitSim
  exact ⟨_,admitSim,setup_correct s d head rest,
    distance_le_core_add_family_of_public_hiding s d head rest δ ε run hide hc hf⟩

end CredProofs.Theory.Composition.Privacy

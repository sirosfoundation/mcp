import CredProofs.Theory.Reuse.Refresh
import CredProofs.Theory.Reuse.Views

/-! §VI.B and App. E. Agreement concerns the positions read by the suite. Commitment parameters remain visible. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Theory.Reuse.Selected
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.Distance Lemmas.Probability.Independent Refresh
open CredProofs.Theory.Composition.Privacy
variable {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}

noncomputable def used (q : f.Request) (s : Fin N) : Bool := by
  classical
  exact decide (∃ i j, q.slots i j = s)

theorem used_iff (q : f.Request) (s : Fin N) :
    used q s = true ↔ ∃ i j, q.slots i j = s := by
  classical
  simp [used]

def append (f : Family c L N) (ms : f.Members) (q : f.Request)
    (make : (Fin N → c.Coin) → f.Witness) (z : Panel c N) : Law (f.Retained ms) := do
  let C := fun i => (z.2 i).1
  let ρ := fun i => (z.2 i).2
  let r ← f.view ms z.1 (q,C) (make ρ)
  return (z.1,C,r)

variable (d : Side f ms) (q : f.Request) (w : d.Input q)

theorem reattach (pad : c.Coin) :
    d.kept w =ᵈ (records c (used q) pad (w.witness.messages ∘ q.positions) >>=
      append f ms q (familyWitness q w.witness)) := by
  apply (Views.kept_real d.installation (w.issuer,q) w.witness).trans
  simp only [records,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  refine EvalDistEq.bind_right (c.tape N) fun ρ => ?_
  have h : familyWitness q w.witness (fun k => if used q k then ρ k else pad) =
      familyWitness q w.witness ρ := by
    funext i
    have parts : (fun k => if used q k then ρ k else pad) ∘ q.slots i = ρ ∘ q.slots i := by
      funext j
      simp only [Function.comp_apply, (used_iff q _).mpr (show ∃ a b, q.slots a b = q.slots i j from
        ⟨i,j,rfl⟩), ite_true]
    simp only [familyWitness,parts]
  simp only [append,record,mark,h]
  exact EvalDistEq.rfl

section Projection
variable {I : Type} {a : Authentication c.Message I L}
  (s : Installation f a) (x : Statement f I) (v : Witness f a)

theorem project_twice :
    (fun z : f.Retained s.members => (z.1,z.2.1)) <$> (s.retain <$> s.real x v) =
      s.front x v := by
  simp only [front,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,retain]

theorem vector_law :
    s.front x v =ᵈ shownVector c (v.messages ∘ x.2.positions) := by
  have H := (Views.kept_real s x v).map
    (fun z : f.Retained s.members => (z.1,z.2.1))
  rw [← project_twice]
  apply H.trans
  simp only [map_bind,map_pure]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  refine EvalDistEq.bind_right (c.tape N) fun ρ => ?_
  exact EvalDistEq.bind_const (Views.predicates s x v u ρ) (pure (u,commitments u x.2 v.messages ρ))
end Projection

theorem front_kept :
    (fun z : f.Retained ms => (z.1,z.2.1)) <$> d.kept w =
      d.installation.front (w.issuer,q) w.witness :=
  project_twice d.installation _ _

theorem front_vector :
    d.installation.front (w.issuer,q) w.witness =ᵈ
      shownVector c (w.witness.messages ∘ q.positions) :=
  vector_law d.installation (w.issuer,q) w.witness

theorem real_distance : Paper.Lem.realCost := by
  intro c L N f ms old new q x y _ _ h
  apply le_antisymm
  · obtain ⟨pad,_⟩ := support_nonempty c.fresh
    rw [distance_congr (reattach new q y pad) (reattach old q x pad),
      distance_congr (front_vector new q y) (front_vector old q x)]
    have same : familyWitness q x.witness = familyWitness q y.witness := by
      funext ρ i
      have hm : x.witness.messages ∘ f.selected q i =
          y.witness.messages ∘ f.selected q i := funext (h.2 i)
      simp only [familyWitness,hm,h.1]
    rw [same]
    apply (distance_bind_le_of_common_kernel _ _ _).trans
    apply liftRecords
    intro k hk
    obtain ⟨i,j,rfl⟩ := (used_iff q k).mp hk
    exact (h.2 i j).symm
  · have H := distance_map (fun z : f.Retained ms => (z.1,z.2.1)) (new.kept y) (old.kept x)
    rw [front_kept,front_kept] at H
    exact H

theorem all_committed : Paper.Lem.coverage := by
  intro c L N f ms old new q x y ok ok' ha hm
  have sel : old.selected new q x y := ⟨ha,fun i j => hm (q.slots i j)⟩
  have eq : x.witness.messages ∘ q.positions = y.witness.messages ∘ q.positions := funext hm
  rw [real_distance old new q x y ok ok' sel,
    distance_congr (front_vector new q y) (front_vector old q x),eq,distance_self]

theorem hidden (hide : c.PublicHiding) (a b : Fin N → c.Message) :
    shownVector c a =ᵈ shownVector c b := by
  refine EvalDistEq.bind_congr_of_support _ fun u hu => ?_
  let p : Fin N → Law c.Coin := fun _ => c.fresh
  let q : Fin N → Law c.Word := fun i => c.commit u (b i) <$> c.fresh
  have law := (map_coords p q (fun i => c.commit u (a i))
    (fun i => commit_same_law_as_dummy_of_public_hiding hide u hu (a i) (b i))).trans
    (map_coords p q (fun i => c.commit u (b i)) (fun _ => EvalDistEq.rfl)).symm
  simpa only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,tape_eq_independent]
    using law.map (Prod.mk u)

theorem only_selected : Paper.Cor.selected := by
  intro c L N f ms old new q x y ok ok' sel hide
  constructor
  · have h := real_distance old new q x y ok ok' sel
    rw [distance_congr ((front_vector new q y).trans
        (hidden hide _ (x.witness.messages ∘ q.positions))) (front_vector old q x),distance_self] at h
    let : MeasurableSpace (f.Retained ms) := ⊤
    exact EvalDistEq.of_evalDist_eq ((measureETVDist_eq_zero_iff _ _).mp h)
  · intro d l r p
    exact (Views.kept_dummy new.installation (y.issuer,q) d r p).trans
      (Views.kept_dummy old.installation (x.issuer,q) d l p).symm

end CredProofs.Theory.Reuse.Selected

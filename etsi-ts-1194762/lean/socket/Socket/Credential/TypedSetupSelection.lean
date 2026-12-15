-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRepresentatives
import Socket.Credential.SetupDependentCommitment

/-! # Choosing public representatives after the commitment setup

The first stage is unchanged. The selector only sees public
parameters, request and issuer key. The charge follows the actual
correlation with the parameters. A finite menu or a conditional
fixed-parameter premise bounds this charge. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.PublicSampler

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Collusion
attribute [local instance] Description.msgEq Point.msgEq

variable (d : Description)
abbrev After := Stmt d → d.PK → d.U → Fin d.N → d.F
variable (pick : After d)

def sampledAfter : Law d where
  setup := d.c.setup
  generate u z pk := d.c.vector u (pick z pk u) <$> d.c.tape d.N u

noncomputable def charge (z : Stmt d) (pk : d.PK) (w : Visible.Witness d) (j : Fin d.N) :=
  Session.average d.c.setup (d.c.localCost (fun _ => w.1 (z.committed j))
    (fun u => pick z pk u j))

theorem afterCost (z : Stmt d) (pk : d.PK) (w : Visible.Witness d) :
    fee d (sampledAfter d pick) z pk w ≤ ∑ j, charge d pick z pk w j := by
  have H := d.c.vectorCost (fun _ => w.1 ∘ z.committed) (pick z pk)
  simp only [Commitment.chosenCost] at H
  exact H

theorem selectedBound (ε : ℝ≥0∞)
    (bound : ∀ z pk w, d.task.relation () (z,pk) w →
      (∑ j, charge d pick z pk w j) ≤ ε)
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    (protocol d (sampledAfter d pick)).Private ((∑ i, δ i) + ε) :=
  sufficient d _ _ (fun z pk w h => (afterCost d pick z pk w).trans (bound z pk w h)) δ loc

/-- K choices per position suffice. They can come from different
valid records. No factor for the number of possible vectors. -/
theorem limited {K : ℕ} (options : Fin K → Select d)
    (possible : ∀ i, Possible d (options i))
    (cover : ∀ z pk u, u ∈ support d.c.setup → ∀ j, ∃ i, pick z pk u j = options i z pk j)
    (η : ℝ≥0∞) (hide : RealPair.PairHiding d η)
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    (protocol d (sampledAfter d pick)).Private
      ((∑ i, δ i) + (d.N : ℝ≥0∞) * ((K : ℝ≥0∞) * η)) := by
  refine selectedBound d pick _ ?_ δ loc
  intro z pk w good
  have each (j : Fin d.N) : charge d pick z pk w j ≤ (K : ℝ≥0∞) * η := by
    let a := w.1 (z.committed j)
    let choices := fun i => options i z pk j
    have H := d.c.menuCost (fun _ => a) (fun u => pick z pk u j)
      (fun _ => a) choices (fun u hu => by
        obtain ⟨i,hi⟩ := cover z pk u hu j
        exact ⟨i,rfl,hi⟩)
    rw [Commitment.chosenCost] at H
    refine H.trans ?_
    have cost (i : Fin K) :
        distance (d.c.single a) (d.c.single (choices i)) ≤ η := by
      obtain ⟨v,hv,eq⟩ := possible i z pk w good j
      let question : Query d := ⟨z,pk,(fun b => if b then v else w),by
        intro b
        cases b
        · exact good
        · exact hv⟩
      unfold choices
      rw [← eq]
      exact hide question j
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => cost i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)

/-- If every supported parameter already suffices for the chosen
values, there is no menu-size factor. -/
theorem supported (η : ℝ≥0∞)
    (pointwise : ∀ z pk w, d.task.relation () (z,pk) w →
      ∀ u ∈ support d.c.setup, ∀ j,
        distance (d.c.apply u (w.1 (z.committed j)) <$> d.c.coins u)
          (d.c.apply u (pick z pk u j) <$> d.c.coins u) ≤ η)
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    (protocol d (sampledAfter d pick)).Private ((∑ i, δ i) + (d.N : ℝ≥0∞) * η) := by
  refine selectedBound d pick _ ?_ δ loc
  intro z pk w good
  have each (j : Fin d.N) : charge d pick z pk w j ≤ η :=
    Session.average_le _ _ (fun u hu => pointwise z pk w good u hu j)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)


/-- Reading a slot and its actual common parameter witnesses the
cost of the setup-dependent representative at that position. -/
theorem readAt (a : d.U → Fin d.N → d.F) (j : Fin d.N) :
    (fun z => (z.1,z.2 j)) <$> d.c.jointly a =ᵈ
      d.c.chosen (fun u => a u j) := by
  simp only [Commitment.jointly,Commitment.chosen,Commitment.exposed,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.bind_right d.c.setup fun u => ?_
  have H := (packages_marginal (Y := fun _ : Fin d.N => d.R)
    (fun _ => d.c.coins u) j).map (fun r => (u,d.c.apply u (a u j) r))
  simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] at H
  exact H

theorem unavoidable (z : Stmt d) (pk : d.PK) (w : Visible.Witness d) (j : Fin d.N) :
    charge d pick z pk w j ≤ fee d (sampledAfter d pick) z pk w := by
  let : MeasurableSpace (d.U × d.G) := ⊤
  rw [charge,← Commitment.chosenCost]
  exact (measureETVDist_congr (readAt d (fun _ => w.1 ∘ z.committed) j).symm
    (readAt d (pick z pk) j).symm).trans_le (distance_map _ _ _)

namespace Series
variable (f : ℕ → Description)
local notation "x" => (Family.args f)
variable (r : ∀ n, After (f n))

def JointCharge := ∃ η, negligible η ∧ ∀ n z pk w,
  (f n).task.relation () (z,pk) w → ∀ j, charge (f n) (r n) z pk w j ≤ η n

theorem after_iff (poly : Cslib.PolynomiallyBounded fun n => (f n).P+1)
    (width : Cslib.PolynomiallyBounded fun n => (f n).N)
    (δ : Sequence.Rates x) (small : negligible (Sequence.mean x δ))
    (loc : ∀ n i, ((x n).methods i).proof.Private (δ n i)) :
    Simulates f (fun n => sampledAfter (f n) (r n)) ↔ JointCharge f r := by
  constructor
  · rintro ⟨η,s,h⟩
    exact ⟨η,s,fun n z pk w ok j => (unavoidable _ _ z pk w j).trans
      (required _ _ _ (h n) z pk w ok)⟩
  · rintro ⟨η,s,h⟩
    refine ⟨_,(Sequence.sum_small x poly δ small).add (s.polynomiallyBounded_mul width),
      fun n => selectedBound (f n) (r n) _ ?_ (δ n) (loc n)⟩
    intro z pk w ok
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h n z pk w ok j)

end Series

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.PublicSampler

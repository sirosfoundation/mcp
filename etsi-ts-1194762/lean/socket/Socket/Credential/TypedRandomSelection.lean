-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.RandomSelection
import Socket.Credential.TypedRepresentatives

/-! # Randomized public selection under fixed-pair hiding

A public algorithm may select correlated values for all commitments
after seeing their parameters. Compare it to any reference sampler
that can select each value at its own position in some true answer.
This reference is for analysis only. The simulator need not run it. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.PublicSampler.Lottery

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Collusion Commitment
attribute [local instance] Description.msgEq Point.msgEq

variable (d : Description)
abbrev SelectAfter := Stmt d → d.PK → d.U → ProbComp (Fin d.N → d.F)
abbrev Reference := Stmt d → d.PK → ProbComp (Fin d.N → d.F)
variable (pick : SelectAfter d) (ref : Reference d)

def sampler : Law d where
  setup := d.c.setup
  generate u z pk := do
    let a ← pick z pk u
    d.c.vector u a <$> d.c.tape d.N u

def Covers : Prop :=
  ∀ z pk w, d.task.relation () (z,pk) w → ∀ a ∈ support (ref z pk), ∀ j,
    ∃ v, d.task.relation () (z,pk) v ∧ v.1 (z.committed j) = a j

noncomputable def cost (z : Stmt d) (pk : d.PK) :=
  min (distance (exposed d.c.setup (pick z pk)) (exposed d.c.setup (fun _ => ref z pk)))
    (∑ j, Commitment.Lottery.perSlot d.c (pick z pk) j ((fun a => a j) <$> ref z pk))

theorem pointwise (cover : Covers d ref) (η : ℝ≥0∞) (hide : RealPair.PairHiding d η)
    (z : Stmt d) (pk : d.PK) (w : Visible.Witness d) (valid : d.task.relation () (z,pk) w) :
    fee d (sampler d pick) z pk w ≤ (d.N : ℝ≥0∞)*η + cost d pick ref z pk := by
  let m := w.1 ∘ z.committed
  have E (a : Fin d.N → d.F) (h : a ∈ support (ref z pk)) (j : Fin d.N) :
      distance (d.c.single (m j)) (d.c.single (a j)) ≤ η := by
    obtain ⟨v,hv,eq⟩ := cover z pk w valid a h j
    let q : Query d := ⟨z,pk,(fun b => if b then v else w),by
      intro b
      cases b
      · exact valid
      · exact hv⟩
    rw [← eq]
    exact hide q j
  let marg := fun j : Fin d.N => (fun a => a j) <$> ref z pk
  have M (j : Fin d.N) (b : d.F) (h : b ∈ support (marg j)) :
      distance (d.c.single (m j)) (d.c.single b) ≤ η := by
    rw [show marg j = (fun a => a j) <$> ref z pk from rfl,support_map] at h
    obtain ⟨a,ha,rfl⟩ := h
    exact E a ha j
  have B := Commitment.Lottery.combine d.c m (pick z pk) (ref z pk) marg (fun _ => η) E M
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at B
  exact B

theorem randomized (cover : Covers d ref) (η : ℝ≥0∞) (hide : RealPair.PairHiding d η)
    (ρ : ℝ≥0∞)
    (close : ∀ z pk w, d.task.relation () (z,pk) w → cost d pick ref z pk ≤ ρ)
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    (protocol d (sampler d pick)).Private ((∑ i, δ i) + ((d.N : ℝ≥0∞)*η + ρ)) :=
  sufficient d _ _ (fun z pk w h => (pointwise d pick ref cover η hide z pk w h).trans
    (add_le_add le_rfl (close z pk w h))) δ loc

/-- Only one choice at a time has to be independent of setup. -/
theorem perPosition (cover : Covers d ref) (η : ℝ≥0∞) (hide : RealPair.PairHiding d η)
    (each : ∀ z pk w, d.task.relation () (z,pk) w → ∀ j,
      Commitment.Lottery.atSlot j <$> exposed d.c.setup (pick z pk) =ᵈ
        exposed d.c.setup (fun _ => (fun a => a j) <$> ref z pk))
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    (protocol d (sampler d pick)).Private ((∑ i, δ i) + (d.N : ℝ≥0∞)*η) := by
  rw [← add_zero ((d.N : ℝ≥0∞)*η)]
  refine randomized d pick ref cover η hide 0 ?_ δ loc
  intro z pk w valid
  refine (min_le_right _ _).trans (Finset.sum_nonpos (fun j _ => ?_))
  let : MeasurableSpace (d.U × d.F) := ⊤
  exact (measureETVDist_congr (each z pk w valid j) EvalDistEq.rfl).le.trans_eq
    (measureETVDist_self _)

/-- Arbitrary correlations between choices at different positions
are harmless if the entire vector was sampled independently of setup. -/
theorem freeChoice (cover : Covers d ref) (η : ℝ≥0∞) (hide : RealPair.PairHiding d η)
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    (protocol d (sampler d (fun z pk _ => ref z pk))).Private
      ((∑ i, δ i) + (d.N : ℝ≥0∞)*η) := by
  rw [← add_zero ((d.N : ℝ≥0∞)*η)]
  refine randomized d _ ref cover η hide 0 ?_ δ loc
  intro z pk w _
  exact (min_le_left _ _).trans (Session.same _).le

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.PublicSampler.Lottery

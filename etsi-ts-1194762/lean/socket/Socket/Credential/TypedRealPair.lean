-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PublicCommitmentSimulation
import Socket.Credential.TypedStatisticalSetup
import Socket.Credential.TypedLinkVisits

/-! # Witness privacy at the actual visible commitment values

Compare full presentations including the credential proof, at one
fixed request and public key. No condition refers to a dummy message
or to the behavior of commitments outside true witness choices. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.RealPair

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Collusion
attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (q : Query d)

local notation "sys" => system d.c d.verify d.phi d.core d.plugins
local notation "inst" => links d.c d.verify d.phi d.core d.plugins
local notation "attachAt" => Typed.attach d.c d.verify d.phi d.core d.plugins q.statement

abbrev position (b : Bool) (j : Fin d.N) := (q.holder b).1 (q.statement.committed j)

noncomputable def slot (j : Fin d.N) :=
  distance (d.c.single (position d q false j)) (d.c.single (position d q true j))

noncomputable def publicCost :=
  distance (d.c.shownVector (position d q false)) (d.c.shownVector (position d q true))

noncomputable def loss :=
  distance (d.protocol.honest () (q.statement,q.issuer) (q.holder false))
    (d.protocol.honest () (q.statement,q.issuer) (q.holder true))

theorem compare (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    publicCost d q ≤ loss d q ∧
      loss d q ≤ (∑ i, δ i) + publicCost d q + (∑ i, δ i) := by
  unfold loss Description.protocol
  rw [honest_eq,honest_eq]
  exact Composite.compareReal sys d.c inst d.dummy q.statement q.issuer
    (attachAt (q.holder false)).2 (attachAt (q.holder true)).2 (q.ok false) (q.ok true) δ loc

theorem slotLower (j : Fin d.N) : slot d q j ≤ loss d q :=
  Visible.distinguish d q.statement q.issuer (q.holder false) j (q.holder true)

theorem slotUpper : publicCost d q ≤ ∑ j, slot d q j := by
  obtain ⟨u,_⟩ := support_nonempty d.c.setup
  obtain ⟨r,_⟩ := support_nonempty (d.c.coins u)
  have noKeep : ∀ j, false = true → position d q false j = position d q true j :=
    fun _ e => nomatch e
  have E := d.c.opening_distance (fun _ : Fin d.N => false) r
    (position d q false) (position d q true) noKeep
  exact E.ge.trans (d.c.vectorPayment _ _ _ _ noKeep)

theorem upper (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    loss d q ≤ (∑ i, δ i) + (∑ j, slot d q j) + (∑ i, δ i) :=
  (compare d q δ loc).2.trans (add_le_add (add_le_add le_rfl (slotUpper d q)) le_rfl)

theorem exact (loc : ∀ i, (d.point.methods i).proof.Private 0) :
    loss d q = publicCost d q := by
  have H := compare d q (fun _ => 0) loc
  rw [Finset.sum_const_zero,zero_add,add_zero] at H
  exact le_antisymm H.2 H.1


/-- Only need to hide two values when they occur at the same
coordinate in two answers to the very same public question. -/
def PairHiding (η : ℝ≥0∞) := ∀ t : Query d, ∀ j, slot d t j ≤ η

theorem pairBound (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i))
    (η : ℝ≥0∞) (hide : PairHiding d η) :
    loss d q ≤ (∑ i, δ i) + (d.N : ℝ≥0∞) * η + (∑ i, δ i) := by
  refine (upper d q δ loc).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hide q j)

namespace Series
variable (f : ℕ → Description)
local notation "x" => (Family.args f)
def PrivatePair := ∃ η, negligible η ∧ ∀ n t, loss (f n) t ≤ η n
def SameQuestion := ∃ η, negligible η ∧ ∀ n, PairHiding (f n) (η n)

theorem private_iff (poly : Cslib.PolynomiallyBounded fun n => (f n).P+1)
    (width : Cslib.PolynomiallyBounded fun n => (f n).N)
    (δ : Sequence.Rates x) (small : negligible (Sequence.mean x δ))
    (loc : ∀ n i, ((x n).methods i).proof.Private (δ n i)) :
    PrivatePair f ↔ SameQuestion f := by
  constructor
  · rintro ⟨η,s,h⟩
    exact ⟨η,s,fun n t j => (slotLower _ _ j).trans (h n t)⟩
  · rintro ⟨η,s,h⟩
    have H := Sequence.sum_small x poly δ small
    exact ⟨_,(H.add (s.polynomiallyBounded_mul width)).add H,fun n t =>
      pairBound _ t (δ n) (loc n) _ (h n)⟩
end Series

open Session Session.Visible
variable {S : Type} (play : Play d S) (start : Params d → S)

/-- Under a public adaptive schedule, price each request separately. -/
theorem weighted (weights : Query d → ℝ≥0∞) (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    tv (experiment d play start false) (experiment d play start true) ≤
      (∑' t, weights t * ((∑ i, δ i) + publicCost d t + (∑ i, δ i))) +
        over d play start weights :=
  smooth _ _ _ play start weights _ (fun t => (compare d t δ loc).2)

/-- With exact local simulation and exact hiding on the possible
pairs, all adaptive histories have exactly the same law. -/
theorem linked (loc : ∀ i, (d.point.methods i).proof.Private 0)
    (hide : PairHiding d 0) :
    experiment d play start false =ᵈ experiment d play start true := by
  have E := perSetup d play start (fun _ => 0) (by
    intro h hh t
    have H := pairBound d t (fun _ => 0) loc 0 hide
    rw [Finset.sum_const_zero,mul_zero,add_zero,add_zero] at H
    have sameAt := Commitment.supported_law d.protocol.setup
      (fun a => respond d false a t) (fun a => respond d true a t) (eq_of_zero H) h hh
    let : MeasurableSpace (Output d) := ⊤
    exact (measureETVDist_congr sameAt EvalDistEq.rfl).trans_le (same _).le)
  exact eq_of_zero (by simpa [Session.average] using E)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.RealPair

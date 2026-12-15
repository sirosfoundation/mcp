-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicSampler
import Socket.Credential.TypedRealPair

/-! # A public choice of one possible value per coordinate

No signature, opening or proof witness needs to be computed by the
selector. The existence statements for distinct positions need not
use the same witness. This assumes a given public selection algorithm
and does not assert an efficient way to find such values. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.PublicSampler

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Collusion
attribute [local instance] Description.msgEq Point.msgEq

variable (d : Description)
abbrev Select := Stmt d → d.PK → Fin d.N → d.F
variable (pick : Select d)

/-- On each true statement, each proposed value occurs at this
position in some valid credential for this statement and key. -/
def Possible : Prop :=
  ∀ z pk w, d.task.relation () (z,pk) w → ∀ j,
    ∃ v, d.task.relation () (z,pk) v ∧ v.1 (z.committed j) = pick z pk j

def sampled : Law d where
  setup := d.c.setup
  generate u z pk := d.c.vector u (pick z pk) <$> d.c.tape d.N u

theorem pointCost (z : Stmt d) (pk : d.PK) (w : Visible.Witness d) :
    fee d (sampled d pick) z pk w ≤ ∑ j : Fin d.N,
      distance (d.c.single (w.1 (z.committed j))) (d.c.single (pick z pk j)) := by
  obtain ⟨u,_⟩ := support_nonempty d.c.setup
  obtain ⟨r,_⟩ := support_nonempty (d.c.coins u)
  have noKeep : ∀ j, false = true → (w.1 ∘ z.committed) j = pick z pk j :=
    fun _ e => nomatch e
  have E := d.c.opening_distance (fun _ : Fin d.N => false) r
    (w.1 ∘ z.committed) (pick z pk) noKeep
  exact E.ge.trans (d.c.vectorPayment _ _ _ _ noKeep)

theorem single (possible : Possible d pick) (η : ℝ≥0∞)
    (hide : RealPair.PairHiding d η) :
    Close d (sampled d pick) ((d.N : ℝ≥0∞) * η) := by
  intro z pk w good
  refine (pointCost d pick z pk w).trans ?_
  have cost (j : Fin d.N) :
      distance (d.c.single (w.1 (z.committed j))) (d.c.single (pick z pk j)) ≤ η := by
    obtain ⟨v,hv,eq⟩ := possible z pk w good j
    let question : Query d := ⟨z,pk,(fun b => if b then v else w),by
      intro b
      cases b
      · exact good
      · exact hv⟩
    rw [← eq]
    exact hide question j
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => cost j)

/-- Simulate all entries with one public selection per commitment.
The selection vector can fail every whole-record validity test. -/
theorem simulate (possible : Possible d pick) (η : ℝ≥0∞)
    (hide : RealPair.PairHiding d η)
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    (protocol d (sampled d pick)).Private ((∑ i, δ i) + (d.N : ℝ≥0∞) * η) :=
  sufficient d _ _ (single d pick possible η hide) δ loc

/-- A common simulator for both credentials gives the reverse bound. -/
theorem two (g : Law d) (η : ℝ≥0∞) (priv : (protocol d g).Private η)
    (q : Query d) : RealPair.loss d q ≤ η + η := by
  let : MeasurableSpace (Visible.Full d) := ⊤
  exact (measureETVDist_triangle _ ((protocol d g).fake () (q.statement,q.issuer)) _).trans
    (add_le_add (priv () _ _ (q.ok false))
      ((measureETVDist_comm _ _).trans_le (priv () _ _ (q.ok true))))


/-- The selector never has to compare two views or obtain either
real input. Perfect real-pair privacy implies exact simulation. -/
theorem exactRepresentative (possible : Possible d pick)
    (loc : ∀ i, (d.point.methods i).proof.Private 0)
    (same : ∀ t : Query d, RealPair.loss d t = 0) :
    (protocol d (sampled d pick)).Private 0 := by
  have hide : RealPair.PairHiding d 0 := fun t j =>
    (RealPair.slotLower d t j).trans (same t).le
  have H := simulate d pick possible 0 hide (fun _ => 0) loc
  rwa [Finset.sum_const_zero,mul_zero,add_zero] at H

namespace Series
variable (f : ℕ → Description)
local notation "x" => (Family.args f)
abbrev Selectors := ∀ n, Select (f n)
abbrev Laws := ∀ n, Law (f n)

def Simulates (g : Laws f) := ∃ η, negligible η ∧ ∀ n, (protocol (f n) (g n)).Private (η n)

theorem real (g : Laws f) (s : Simulates f g) : RealPair.Series.PrivatePair f := by
  obtain ⟨η,small,priv⟩ := s
  exact ⟨_,small.add small,fun n t => two _ _ _ (priv n) t⟩

/-- Fixed public input and two eligible credentials. The selector
runs from public inputs and returns a possible value per slot.
The sole arithmetical use of the vector width is to sum the losses.
All runtime and uniformity obligations on the selector are external. -/
theorem equivalent (r : Selectors f) (possible : ∀ n, Possible (f n) (r n))
    (poly : Cslib.PolynomiallyBounded fun n => (f n).P+1)
    (width : Cslib.PolynomiallyBounded fun n => (f n).N)
    (δ : Sequence.Rates x) (small : negligible (Sequence.mean x δ))
    (loc : ∀ n i, ((x n).methods i).proof.Private (δ n i)) :
    RealPair.Series.PrivatePair f ↔ Simulates f (fun n => sampled (f n) (r n)) := by
  refine ⟨?_,real f _⟩
  rintro ⟨η,s,h⟩
  have hide : ∀ n, RealPair.PairHiding (f n) (η n) :=
    fun n t j => (RealPair.slotLower _ _ j).trans (h n t)
  exact ⟨_,(Sequence.sum_small x poly δ small).add (s.polynomiallyBounded_mul width),
    fun n => simulate (f n) (r n) (possible n) _ (hide n) (δ n) (loc n)⟩

end Series

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.PublicSampler

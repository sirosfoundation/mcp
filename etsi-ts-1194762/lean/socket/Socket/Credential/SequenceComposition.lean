-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SequenceKnowledge

/-! # A family of composed proofs for arbitrary credential cores

All algorithms, including both setups and the simulated prover, belong
to the given family. Admissibility is a predicate on whole indexed
programs. A proof that a computational model meets the closure and
security hypotheses remains external. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Sequence

open Independent OracleComp OracleSpec ENNReal MeasureTheory Filter

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Composite
variable (x : ℕ → Point)
attribute [local instance] Point.msgEq

variable (a : Policy x)

def Perfect : Prop := ∀ n, (x n).system.Complete

def Reliable : Prop := ∃ η, negligible η ∧ ∀ n, (x n).system.Failure (η n)

def Statistical : Prop := ∃ δ, negligible δ ∧ ∀ n, (x n).system.Private (δ n)

abbrev Rates := ∀ n, (x n).Index → ℝ≥0∞

noncomputable def mean (d : Rates x) (n : ℕ) :=
  (∑ i, d n i) / (((x n).P+1 : ℕ) : ℝ≥0∞)

theorem sum_small (poly : Cslib.PolynomiallyBounded fun n => (x n).P+1)
    (d : Rates x) (small : negligible (mean x d)) :
    negligible fun n => ∑ i, d n i := by
  refine negligible_of_eventuallyLE ?_ (small.polynomiallyBounded_mul poly)
  refine Eventually.of_forall fun n => ?_
  simp only [mean,ENNReal.mul_div_cancel (by simp : (((x n).P+1 : ℕ) : ℝ≥0∞) ≠ 0)
    (by simp)]
  exact le_rfl

theorem complete (h : ∀ n i, ((x n).methods i).proof.Complete) : Perfect x := by
  intro n
  exact Composite.complete (x n).whole (x n).commit
    (installed (x n).request (x n).commit (x n).methods (x n).ports)
    (x n).dummy (h n)

theorem reliable (poly : Cslib.PolynomiallyBounded fun n => (x n).P+1)
    (η : Rates x) (small : negligible (mean x η))
    (h : ∀ n i, ((x n).methods i).proof.Failure (η n i)) : Reliable x := by
  refine ⟨_,sum_small x poly η small,fun n => ?_⟩
  exact Composite.failure (x n).whole (x n).commit
    (installed (x n).request (x n).commit (x n).methods (x n).ports)
    (x n).dummy (η n) (h n)

theorem statistical (poly : Cslib.PolynomiallyBounded fun n => (x n).P+1)
    (δ : Rates x) (small : negligible (mean x δ))
    (h : ∀ n i, ((x n).methods i).proof.Private (δ n i))
    (hide : ∀ n, (x n).commit.PublicHiding) : Statistical x := by
  refine ⟨_,sum_small x poly δ small,fun n => ?_⟩
  exact Composite.privacy (x n).whole (x n).commit
    (installed (x n).request (x n).commit (x n).methods (x n).ports)
    (x n).dummy (δ n) (h n) (hide n)

/-- A single conditional result for all three requirements. The
knowledge game allows statement selection after seeing the setup.
Simulation compares distributions on each true instance, keeping
the full public parameters and all commitments in the view. -/
theorem compose
    (poly : Cslib.PolynomiallyBounded fun n => (x n).P+1)
    (closure : Closed x a) (readers : RandomRole x a)
    (binding : Secure x a) (hide : ∀ n, (x n).commit.PublicHiding)
    (h : ∀ n i, ((x n).methods i).proof.Complete)
    (δ : Rates x) (small : negligible (mean x δ))
    (priv : ∀ n i, ((x n).methods i).proof.Private (δ n i)) :
    Perfect x ∧ Knowledge x a ∧ Statistical x :=
  ⟨complete x h,knowledge x a poly closure readers binding,
    statistical x poly δ small priv hide⟩

theorem composeWithFailures
    (poly : Cslib.PolynomiallyBounded fun n => (x n).P+1)
    (closure : Closed x a) (readers : RandomRole x a)
    (binding : Secure x a) (hide : ∀ n, (x n).commit.PublicHiding)
    (η : Rates x) (rare : negligible (mean x η))
    (h : ∀ n i, ((x n).methods i).proof.Failure (η n i))
    (δ : Rates x) (small : negligible (mean x δ))
    (priv : ∀ n i, ((x n).methods i).proof.Private (δ n i)) :
    Reliable x ∧ Knowledge x a ∧ Statistical x :=
  ⟨reliable x poly η rare h,knowledge x a poly closure readers binding,
    statistical x poly δ small priv hide⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Sequence

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
-- The marginal calculation follows IndependentCompleteness.
import Spec.Composition.Honest
import Proofs.Composition.Products

namespace Proofs.Products
open Spec OracleComp OracleSpec ENNReal MeasureTheory
noncomputable section
variable {n : ℕ} {Y : Fin n → Type}

theorem marginal (p : (i : Fin n) → ProbComp (Y i)) (i : Fin n) :
    (fun z => z i) <$> samples p =ᵈ p i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [cons,map_bind]
    cases i using Fin.cases with
    | zero =>
      simp only [Functor.map_map,Fin.cons_zero]
      exact EvalDistEq.trans (my := p 0 >>= pure)
        (EvalDistEq.bind_right _ (fun a => by
          simp only [map_eq_bind_pure_comp, Function.comp_def]
          exact EvalDistEq.bind_const _ _)) (by simp)
    | succ i =>
      simp only [Functor.map_map,Fin.cons_succ]
      exact (EvalDistEq.bind_const _ _).trans (ih (Y := fun j => Y j.succ) (fun j => p j.succ) i)

end
end Proofs.Products

namespace Proofs.Composition
open Spec Spec.Presentation OracleComp OracleSpec ENNReal MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {F R U G Context : Type} {L N P : ℕ}
    (c : Commitment F R U G) (a : Core F R U G Context L N)
    (f : Family F R U G Context L N P)

theorem familyComplete (h : ∀ j, (f.slot c j).Complete) : (f.view c).Complete := by
  intro u x w ok
  apply (prEvent_eq_one_iff _ _).mpr
  intro z hz j
  have H := h j u (Request.inputAt f x.1 x.2 j) (w j) (ok j)
  exact (prEvent_eq_one_iff _ _).mp H _ (Products.product_support
    (Y := fun j => f.Setup j × f.Proof j)
    (fun j => (f.slot c j).honest u (Request.inputAt f x.1 x.2 j) (w j)) hz j)

theorem familyFailure (ε : Fin P → ℝ≥0∞)
    (h : ∀ j, (f.slot c j).FailureOn c.setup (ε j)) :
    (f.view c).FailureOn c.setup (∑ j, ε j) := by
  intro u hu x w ok
  let act (j : Fin P) : ProbComp (f.Setup j × f.Proof j) :=
    (f.slot c j).honest u (Request.inputAt f x.1 x.2 j) (w j)
  let bad (j : Fin P) (y : f.Setup j × f.Proof j) :=
    ¬ (f.slot c j).accepts u (Request.inputAt f x.1 x.2 j) y
  refine le_trans (b := Pr{let z ← samples act}[∃ j, bad j (z j)]) ?_ ?_
  · refine prEvent_mono _ _ _ (fun z hn => ?_)
    exact not_forall.mp hn
  · refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have eq := (Products.marginal act j).prEvent_eq (bad j)
    rw [prEvent_map] at eq
    exact eq.trans_le (h j u hu _ _ (ok j))

theorem familyPrivacy (δ : Fin P → ℝ≥0∞)
    (h : ∀ j, (f.slot c j).PrivateOn c.setup (δ j)) :
    (f.view c).PrivateOn c.setup (∑ j, δ j) := by
  intro u hu x w ok
  exact Products.product_distance (Y := fun j => f.Setup j × f.Proof j)
    (fun j => (f.slot c j).honest u (Request.inputAt f x.1 x.2 j) (w j))
    (fun j => (f.slot c j).simulate u (Request.inputAt f x.1 x.2 j))
    δ (fun j => h j u hu _ _ (ok j))

end
end Proofs.Composition

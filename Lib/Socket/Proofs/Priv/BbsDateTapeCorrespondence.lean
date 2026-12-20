-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateWordHolder

/-! # The uniform reserved tape has the same BBS retry law as online sampling -/

open OracleComp OracleSpec

namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [SampleableType F] [SampleableType (Nonzero F)] [DecidableEq (Address F G G₂ u n)]

omit [SampleableType (Nonzero F)] in
private theorem prepareFromTape_eq (s : Statement F G G₂ u) (w : Witness F G u) :
    (prepareFromTape s w <$> ($ᵗ AttemptTape F u)) =ᵈ rawPrepare s w := by
  classical
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [rawPrepare, map_bind, map_pure]
  refine EvalDistEq.bind_right ($ᵗ (F × F) : ProbComp _) fun r => ?_
  by_cases hr : Ready r
  · simp only [hr, dite_true, prepareFromTape]
    exact EvalDistEq.rfl
  · simp only [hr, dite_false, prepareFromTape]
    exact EvalDistEq.bind_const _ _

private def vectorConsEquiv (A : Type) (n : ℕ) : A × (Fin n → A) ≃ (Fin (n + 1) → A) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by simp
  right_inv v := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [Fin.tail]

/-- The eager uniform tapes and the original online retry body produce exactly the same proof
and cache law. Unused tapes are discarded after early success. -/
theorem coreFromTape_uniform_eq (s : Statement F G G₂ u) (w : Witness F G u)
    (k : ℕ) (σ : Cache (Address F G G₂ u n) F) :
    (($ᵗ (Fin k → AttemptTape F u)) >>= fun t => (simulateQ roImpl (coreFromTape s w t)).run σ) =ᵈ
      (simulateQ roImpl (entry.fsRunPrepared rawPrepare (bbsHash (n := n)) s w k)).run σ := by
  induction k generalizing σ with
  | zero =>
    simp only [coreFromTape, EntryProver.fsRunPrepared, simulateQ_pure, StateT.run_pure]
    exact EvalDistEq.bind_const _ _
  | succ k ih =>
    have pair : (($ᵗ AttemptTape F u) >>= fun a => ($ᵗ (Fin k → AttemptTape F u)) >>= fun t =>
        pure (Fin.cons (α := fun _ => AttemptTape F u) a t)) =ᵈ
        ($ᵗ (Fin (k + 1) → AttemptTape F u) : ProbComp _) := by
      refine SampleableType.evalDistEq_uniformSample_pair_of_bijective
        (f := fun (a : AttemptTape F u) (t : Fin k → AttemptTape F u) =>
          Fin.cons (α := fun _ => AttemptTape F u) a t) ?_
      change Function.Bijective (fun p : AttemptTape F u × (Fin k → AttemptTape F u) =>
        Fin.cons (α := fun _ => AttemptTape F u) p.1 p.2)
      exact (vectorConsEquiv (AttemptTape F u) k).bijective
    refine (EvalDistEq.bind_left pair _).symm.trans ?_
    rw [run_fsRunPrepared_succ]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_left (prepareFromTape_eq s w) _)
    simp only [bind_assoc, pure_bind, bind_map_left, coreFromTape, Fin.cons_zero, Fin.tail_cons]
    refine EvalDistEq.bind_right ($ᵗ AttemptTape F u : ProbComp _) fun a => ?_
    cases h : prepareFromTape s w a with
    | none => exact ih σ
    | some prep =>
      obtain ⟨firstMessage, t⟩ := prep
      have he : firstMessage = first s w t := by
        unfold prepareFromTape at h
        split at h
        · cases h; rfl
        · contradiction
      subst firstMessage
      simp only [queryChal, simulateQ_bind, StateT.run_bind, simulateQ_spec_query, entry, pure_bind]
      refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin k → AttemptTape F u) : ProbComp _)
        ((roStep (bbsHash s (first s w t))).run σ) _).trans ?_
      refine EvalDistEq.bind_right _ fun y => ?_
      cases hf : finalize s (first s w t) y.1 (responses w t y.1)
      · exact ih y.2
      · simp only [simulateQ_pure, StateT.run_pure]
        exact EvalDistEq.bind_const _ _

end Socket.BbsDate.Profile

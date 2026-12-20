/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
SPDX-License-Identifier: Apache-2.0

Modified by The SIROS Foundation, 2026: `Rewinding.collectChildren_counted`
(VCVio/CryptoFoundations/Rewinding/ThresholdRound.lean, VCV-io main 1527575657) generalized from
the Boolean `acceptanceChild` to a child that reruns at a key and keeps an optional witness of the
rerun's output (`keyChild`), against a table of complete-run outputs.
-/
import Star.Table

/-!
# 3.1 The counted law of a without-replacement round on a table

Against a fixed table `T` of complete-run outputs, answered with VCV-io's counter
(`Rewinding.coins + Rewinding.counted T`), collecting children without replacement returns the
witnesses of the drawn values that have one, and its counter grows by the number of draws, which
are the draws of `ProbComp.drawUntil` with the acceptance "has a witness"
(`collectChildren_counted_table`).
-/

open OracleComp OracleSpec Rewinding

namespace Star

/-- A child that reruns at `key x` and keeps the witness `o x a` of the rerun's output `a`. -/
def keyChild {C Q α W : Type} (key : C → Q) (o : C → α → Option W) (x : C) :
    OracleComp (unifSpec + rerunSpec Q α) (Option W) := do
  let a ← liftM ((rerunSpec Q α).query (key x))
  pure (o x a)

/-- **The counted law of collecting children on a table.** -/
theorem collectChildren_counted_table {C Q α W : Type} (T : Q → α) (key : C → Q)
    (o : C → α → Option W) (n : ℕ) :
    ∀ (r : ℕ) (pool : List C), pool.length = n → ∀ count : ℕ,
    (simulateQ (coins (S := ℕ) + counted T)
      (collectChildren (fun n => (liftM (unifSpec.query n) :
        OracleComp (unifSpec + rerunSpec Q α) (Fin (n + 1)))) (keyChild key o) r pool)).run
        count =
      (fun d => (d.filterMap fun x => o x (T (key x)), count + d.length)) <$>
        ProbComp.drawUntil (fun x => (o x (T (key x))).isSome) r pool := by
  induction n with
  | zero =>
      intro r pool hp count
      obtain rfl := List.length_eq_zero_iff.mp hp
      simp
  | succ n ih =>
      simp only [coins] at ih
      intro r pool hp count
      cases r with
      | zero => simp
      | succ r =>
          cases pool with
          | nil => simp
          | cons c cs =>
              rw [collectChildren_cons, ProbComp.drawUntil_cons]
              simp only [simulateQ_bind, StateT.run_bind, map_bind]
              simp only [QueryImpl.simulateQ_add_liftM_query_left, coins,
                QueryImpl.liftTarget_apply_run, QueryImpl.ofLift_apply, bind_map_left]
              simp only [keyChild, simulateQ_bind, simulateQ_pure,
                QueryImpl.simulateQ_add_liftM_query_right, counted]
              simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind]
              congr 1
              funext i
              have hi : (i : ℕ) < (c :: cs).length := by simpa using i.isLt
              have hlen : ((c :: cs).eraseIdx i).length = n := by
                rw [List.length_eraseIdx_of_lt hi]; omega
              cases hacc : o (c :: cs)[(i : ℕ)] (T (key (c :: cs)[(i : ℕ)])) with
              | none =>
                  rw [ih _ _ hlen]
                  simp [Functor.map_map, hacc, Nat.add_comm, Nat.add_left_comm]
              | some w =>
                  rw [simulateQ_map, StateT.run_map, ih _ _ hlen]
                  simp [Functor.map_map, hacc, Nat.add_comm, Nat.add_left_comm]

end Star

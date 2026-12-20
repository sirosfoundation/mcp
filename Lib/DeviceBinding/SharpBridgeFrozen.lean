-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeLift

/-! A common private draw fixes a whole table of deterministic responses.
The first rerun fills just the required private tape entries. All subsequent
reruns see the same draw. The algorithm's own coins and counter are retained. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Frozen
variable {Q A T B : Type} (draw : ProbComp T) (F : T → Q → A)

private theorem settled (run : Q → ProbComp A) (f : Q → A) (w : fixedTape.World)
    (det : ∀ q, (fixedTape.runWorld run q).run w = pure (f q,w))
    (alg : OracleComp (unifSpec + rerunSpec Q A) B) (m : ℕ) :
    (fun z => (z.1,z.2.2)) <$>
        (simulateQ (coins (S := fixedTape.World × ℕ) + fixedTape.rerun run) alg).run (w,m) =
      (simulateQ (coins (S := ℕ) + counted f) alg).run m := by
  rw [fixedTape.algorithm_of_settled run f w det alg m,Functor.map_map]
  exact id_map _

private def rows (q : Q) : ProbComp A := (fun t => F t q) <$> draw

local notation "R" => rows draw F

private theorem cached (z : T × fixedTape.World × fixedTape.Cursor)
    (h : z ∈ support ((simulateQ fixedTape.answer draw).run (fixedTape.empty,fixedTape.begin))) :
    ∀ q, (fixedTape.runWorld R q).run z.2.1 = pure (F z.1 q,z.2.1) := by
  intro q
  simp only [ResetPolicy.runWorld, StateT.run_mk, rows, simulateQ_map, StateT.run_map,
    fixedTape.frozen_run draw _ _ _ z h le_rfl, map_pure]

private theorem table (alg : OracleComp (unifSpec + rerunSpec Q A) B) :
    fixedTape.attempt R alg =ᵈ (draw >>= fun t =>
      (simulateQ (coins (S := ℕ) + counted (F t)) alg).run 0) := by
  induction alg using OracleComp.inductionOn with
  | pure a =>
    simp only [ResetPolicy.attempt,simulateQ_pure,StateT.run_pure,map_pure]
    exact (EvalDistEq.bind_const _ _).symm
  | query_bind j k ih =>
    cases j with
    | inl j =>
      simp only [ResetPolicy.attempt,simulateQ_bind,simulateQ_spec_query,
        QueryImpl.add_apply_inl, StateT.run_bind, coins, QueryImpl.liftTarget_apply_run,
        bind_map_left, map_bind, QueryImpl.ofLift_apply]
      exact (EvalDistEq.bind_right _ ih).trans (EvalDistEq.bind_bind_swap _ _ _)
    | inr q =>
      have law : (fun z => z.1) <$>
          (simulateQ fixedTape.answer draw).run (fixedTape.empty,fixedTape.begin) = draw :=
        FixedTape.run'_simulateQ_answer_of_fresh draw ∅ (fun _ => 0) (fun _ _ _ => rfl)
      simp only [ResetPolicy.attempt,simulateQ_bind,simulateQ_spec_query,
        QueryImpl.add_apply_inr,StateT.run_bind,fixedTape.rerun_run,bind_map_left,
        map_bind,counted,StateT.run_modify,StateT.run_pure,pure_bind]
      suffices lift : ∀ a b : ProbComp (B × ℕ), a = b → a =ᵈ b by
        apply lift
        conv_rhs => lhs; rw [← law]
        simp only [ResetPolicy.runWorld,StateT.run_mk,rows,simulateQ_map,StateT.run_map,bind_map_left]
        apply OracleComp.bind_congr_of_forall_mem_support _
        intro z hz
        exact settled R (F z.1) z.2.1 (cached draw F z hz) (k (F z.1 q)) 1
      rintro a _ rfl
      exact EvalDistEq.refl a

theorem attempt (alg : OracleComp (unifSpec + rerunSpec Q A) B) :
    fixedTape.attempt (fun q => (fun t => F t q) <$> draw) alg =ᵈ (draw >>= fun t =>
      fixedTape.attempt (fun q => pure (F t q)) alg) := by
  refine (table draw F alg).trans ?_
  apply EvalDistEq.bind_right
  intro t
  rw [ResetPolicy.attempt,settled _ (F t) _ _]
  intro q
  simp [ResetPolicy.runWorld]

end Frozen
end DeviceBinding.SharpDate.Bridge

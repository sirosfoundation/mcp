-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DerivedAuxForward
import VCVio.EvalDist.MeasureTVDist.Event

namespace DeviceBinding.DerivedAuxiliary

open OracleComp OracleSpec ENNReal Socket

variable {H Root Index Word U S Out : Type} {aux : OracleSpec U}
variable [DecidableEq H] [DecidableEq Root] [DecidableEq Index] [Fintype Root] [Fintype Index]
variable [SampleableType Root] [SampleableType Word] [Inhabited Word]

/-- Run the actual translated prover against the ideal tuple oracle and the
same auxiliary handler, then read the verifier's tuples from that cache. -/
noncomputable def tupleExperiment (keys : Out × S → List H)
    (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out) (start : S) :
    ProbComp ((Out × S) × List (Root × (Index → Word))) := do
  let z ← (simulateQ (separateImpl Socket.roImpl handler) (forward p)).run (start, fun _ => none)
  let v ← ((keys (z.1, z.2.1)).mapM
    (Socket.roStep (D := H) (R := Root × (Index → Word)))).run z.2.2
  pure ((z.1, z.2.1), v.1)

omit [DecidableEq Root] [DecidableEq Index] [Fintype Root] [Inhabited Word] in
private theorem tupleCoins {A : Type} (pc : ProbComp A) (st : Cache H (Root × (Index → Word))) :
    (simulateQ Socket.roImpl (liftComp pc (TupleSpec H Root Index Word))).run st =
      (fun z => (z, st)) <$> pc := by
  let ask : QueryImpl (H →ₒ Root × (Index → Word))
      (StateT (Cache H (Root × (Index → Word))) ProbComp) := Socket.roStep
  have he : (Socket.roImpl (D := H) (R := Root × (Index → Word))) =
      Rewinding.coins (S := Cache H (Root × (Index → Word))) + ask := by
    funext t
    cases t <;> rfl
  rw [he]
  change (simulateQ (Rewinding.coins (S := Cache H (Root × (Index → Word))) + ask)
    (liftComp pc (unifSpec + (H →ₒ Root × (Index → Word))))).run st = _
  rw [QueryImpl.simulateQ_add_liftComp_left, Star.coins_run_any]

omit [Fintype Root] in
theorem tupleExperiment_eq (keys : Out × S → List H)
    (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out) (start : S) :
    tupleExperiment keys handler p start = tupleExp keys (inline handler p start) := by
  unfold tupleExperiment tupleExp
  rw [← inline_forward_eq handler p start,
    inline_run Socket.roImpl tupleCoins handler (forward p) start, bind_map_left]

/-- A score may use the retained original auxiliary state and the actual
verifier tuples. In particular it can require original-message freshness. -/
theorem originalScore_le_tuple (keys : Out × S → List H)
    (handler : QueryImpl aux (StateT S ProbComp))
    (p : OracleComp (Source H Root Index Word aux) Out) (start : S)
    (qH qG n : ℕ)
    (hr : IsQueryBoundP p (fun t => baseCost rootCost t = true) qH)
    (hd : IsQueryBoundP p (fun t => baseCost derivationCost t = true) qG)
    (hn : ∀ o, (keys o).length ≤ n)
    (win : (Out × S) × List (Root × (Index → Word)) → Prop) :
    Pr{let z ← originalExperiment keys handler p start}[win z] ≤
      Pr{let z ← tupleExperiment keys handler p start}[win z] +
      ((qH + n) * (qH + n + qG) : ℝ≥0∞) / Fintype.card Root := by
  let : MeasurableSpace ((Out × S) × List (Root × (Index → Word))) := ⊤
  have h := auxiliaryDerivedBridge keys handler p start qH qG n hr hd hn
  rw [← tupleExperiment_eq keys handler p start] at h
  exact (prEvent_le_prEvent_add_measureETVDist _ _ win Measurable.of_discrete).trans
    (add_le_add le_rfl h)

end DeviceBinding.DerivedAuxiliary

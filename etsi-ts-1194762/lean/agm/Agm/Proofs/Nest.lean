-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.Track

/-!
# P5.5 An outer simulation of a stateful inner simulation

`QueryImpl.nest h impl` answers a query of `spec` by running `h`'s stateful answer (over the
oracles `sp`) under `impl`, carrying both states. `simulateQ_nest`: simulating `impl` over a
simulation of `h` is one simulation of `nest h impl`, up to regrouping the states. R2 uses it to
move the key-recovery experiment's signing oracle inside the reduction's game.
-/

namespace Agm

open OracleComp OracleSpec

variable {ι κ : Type} {spec : OracleSpec ι} {sp : OracleSpec κ} {S T : Type}

/-- The nested handler: `h`'s answer, simulated by `impl`, with both states. -/
noncomputable def QueryImpl.nest (h : QueryImpl spec (StateT S (OracleComp sp)))
    (impl : QueryImpl sp (StateT T ProbComp)) : QueryImpl spec (StateT (S × T) ProbComp) :=
  fun q p => (fun x : (spec.Range q × S) × T => (x.1.1, (x.1.2, x.2))) <$>
    (simulateQ impl ((h q).run p.1)).run p.2

/-- **Nested simulation is one simulation.** -/
theorem simulateQ_nest (h : QueryImpl spec (StateT S (OracleComp sp)))
    (impl : QueryImpl sp (StateT T ProbComp)) {α : Type} (prog : OracleComp spec α) (s : S)
    (t : T) :
    (fun x : (α × S) × T => (x.1.1, (x.1.2, x.2))) <$>
        (simulateQ impl ((simulateQ h prog).run s)).run t =
      (simulateQ (QueryImpl.nest h impl) prog).run (s, t) := by
  induction prog using OracleComp.inductionOn generalizing s t with
  | pure v => simp
  | query_bind q next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [show (QueryImpl.nest h impl q).run (s, t) =
          (fun x : (spec.Range q × S) × T => (x.1.1, (x.1.2, x.2))) <$>
            (simulateQ impl ((h q).run s)).run t from rfl, bind_map_left]
      refine bind_congr fun x => ?_
      exact ih x.1.1 x.1.2 x.2

/-- `simulateQ_nest`, solved for the nested run. -/
theorem simulateQ_nest' (h : QueryImpl spec (StateT S (OracleComp sp)))
    (impl : QueryImpl sp (StateT T ProbComp)) {α : Type} (prog : OracleComp spec α) (s : S)
    (t : T) :
    (simulateQ impl ((simulateQ h prog).run s)).run t =
      (fun y : α × S × T => ((y.1, y.2.1), y.2.2)) <$>
        (simulateQ (QueryImpl.nest h impl) prog).run (s, t) := by
  rw [← simulateQ_nest, Functor.map_map]
  simp

end Agm

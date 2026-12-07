-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Perfect

/-! # From a fixed-challenge law to a one-round honest-verifier simulator -/

open OracleComp OracleSpec

namespace Socket

variable {Stmt Wit First State Chal Resp Proof : Type} [SampleableType Chal]
  {relB : Stmt → Wit → Bool}

/-- The HVZK contract presents the successful transcript or a single abort result. -/
def acceptedTranscript (c : Chal) (t : First × Option Resp) : Option (First × Chal × Resp) :=
  t.2.map fun z => (t.1, c, z)

/-- One can draw the challenge first in the honest-verifier experiment because it is independent
of the honest prover's first message. -/
theorem EntryProver.honestExecution_eq_fixedChallenge
    (ep : EntryProver Stmt Wit First State Chal Resp Proof relB) (s : Stmt) (w : Wit) :
    ep.ids.honestExecution s w =ᵈ (($ᵗ Chal) >>= fun c => acceptedTranscript c <$> ep.attemptAt s w c) := by
  simp only [IdenSchemeWithAbort.honestExecution, EntryProver.attemptAt, map_eq_bind_pure_comp,
    bind_assoc, pure_bind]
  exact EvalDistEq.bind_bind_swap _ _ _

/-- A simulator for each fixed challenge supplies the honest-verifier transcript law, including
abort, for the socket's simulation hypothesis. -/
theorem EntryProver.honestExecution_eq_simulator
    (ep : EntryProver Stmt Wit First State Chal Resp Proof relB) (s : Stmt) (w : Wit)
    (sim : Chal → ProbComp (First × Option Resp))
    (law : ∀ c, ep.attemptAt s w c =ᵈ sim c) :
    ep.ids.honestExecution s w =ᵈ (($ᵗ Chal) >>= fun c => acceptedTranscript c <$> sim c) :=
  (ep.honestExecution_eq_fixedChallenge s w).trans
    (EvalDistEq.bind_right _ fun c => EvalDistEq.map (law c) (acceptedTranscript c))

end Socket

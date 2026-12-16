-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.QuerySession
import Socket.Credential.OrderedSession

/-! # Observing an ordered session through queries

Each turn reveals the optional packet and the verifier's optional answer.
Only the handler sees the caches. The observer retains its own state,
including query replies, and can call the same oracle after the last turn.
-/

namespace Socket.Credential.Ordered.Repeated
open OracleComp OracleSpec ENNReal Session

variable {ι Q U W F H R S T : Type} {A : ι → Type}

abbrev Published (F : Type) (A : ι → Type) := Option (Packet F A) × Option Bool

def announcement (y : Delivery F A H R) : Published F A := (y.1.1,y.2)

variable [DecidableEq H] [SampleableType R]

/-- On-path charges still use the actual table after the observer calls.
The common final test is run on the last table, including after refusal. -/
theorem query_bound (p : Plan Q F H R A) (w : Wallet Q U W F H R A) (u : U)
    (b : Simulator Q F H R A) (turns : List (Queries.Turn S H R Q (Published F A)))
    (s : S) (σ : Cache H R) (test : Queries.Test S H R Q (Published F A) T)
    (price : Q → Cache H R → ℝ≥0∞)
    (path : OnPath (held p w u) (fun q τ => Bill p w u b q τ (price q τ))
      ((turns.map (Queries.turn (announcement (H := H) (R := R)))).map Round.step) s σ) :
    tv (Queries.play (Queries.project announcement (held p w u)) turns s σ test)
       (Queries.play (Queries.project announcement (sample p b)) turns s σ test) ≤
      expected (held p w u) price
        ((turns.map (Queries.turn (announcement (H := H) (R := R)))).map Round.step) s σ :=
  (Queries.play_bound announcement turns s σ (held p w u) (sample p b) test).trans
    (expected_bound p w u b _ s σ price path)

end Socket.Credential.Ordered.Repeated

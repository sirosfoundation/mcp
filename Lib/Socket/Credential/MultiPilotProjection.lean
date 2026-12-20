-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiPilot
import Socket.Credential.MultiClient

/-! No issuer query is made for either stored credential until the first
reveal. On the finite service example the projected result agrees exactly. -/
namespace Socket.Credential.MultiUser.Pilot
open OracleComp OracleSpec

def publicRun (b : Fin 2) : ProbComp (Outcome × List ℕ) :=
  Tree.delayed sign (fun m => pure (decide (m ≠ 7))) (fun _ => read)
    (fun z l => pure (z,l)) (script (occupied b)) []

theorem project (b : Fin 2) : publicRun b = visit b := by
  rw [seen]
  have cached (i : Fin 2) : read (occupied i) = pure (i,occupied i) := by
    simp [read,roStep,StateT.run_bind,StateT.run_get,occupied]
  fin_cases b <;> simp [publicRun,script,Tree.delayed,sign,record,cached,expected]

theorem always (coin : ProbComp (Fin 2)) :
    coin >>= publicRun = coin >>= visit := by
  exact bind_congr project

end Socket.Credential.MultiUser.Pilot

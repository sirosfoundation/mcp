-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedCommitmentComparison
import Socket.Credential.TypedConditionalFailure

/-! # A comparison paying only for affected predicates -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

variable (d : Description) (k : Core d)
local notation "Nw" => (install d k)
variable (z : Stmt d) (old : Visible.Witness d) (fresh : Visible.Witness (install d k))
    (pay : Fin d.P → Bool) (δ : Fin d.P → ℝ≥0∞)

theorem affectedLaw (pk : d.PK) (key : k.PK)
    (before : d.task.relation () (z,pk) old)
    (afterOk : (Nw).task.relation () (z,key) fresh)
    (agree : Agrees d z old.1 old.2.2 fresh.1 fresh.2.2 pay)
    (localSim : Simulates d pay δ) :
    distance (law d z fresh.1 fresh.2.2) (law d z old.1 old.2.2) ≤
      Pays d pay δ + commitmentTV d z old.1 fresh.1 + Pays d pay δ := by
  let : MeasurableSpace (Projection d) := ⊤
  refine (measureETVDist_comm (law d z fresh.1 fresh.2.2) (law d z old.1 old.2.2)).trans_le ?_
  exact fullUpper d z old.1 old.2.2 fresh.1 fresh.2.2 pay δ agree localSim
    (fun j _ => before.2.2 j) (fun j _ => afterOk.2.2 j)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared

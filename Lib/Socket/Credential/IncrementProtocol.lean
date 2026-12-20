-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementPrivacy
import Socket.Credential.IncrementStandard

/-! # Adjoining one predicate preserves privacy of the standard protocol

Both directions keep the full observation. No individual guarantee for
the credential proof or for any retained predicate occurs here. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Exchange.Shared
attribute [local instance] Description.msgEq

variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
variable (z : Issue.Stmt (install d e)) (pk : d.PK)
variable (w : Visible.Witness (install d e))

theorem standard_agrees :
    (D).protocol.fake () (z,pk) =ᵈ (extend d e (standard d)).run D z pk :=
  (standard_law d e z pk).trans (simulated d e z pk (standard d)).symm

theorem standard_private (ε δ : ℝ≥0∞)
    (old : d.protocol.Private ε) (safe : (extraSystem d e).proof.Private δ) :
    (D).protocol.Private (ε + δ) := by
  rintro _ ⟨x,k⟩ a h
  let : MeasurableSpace (Visible.Full D) := ⊤
  exact (measureETVDist_congr EvalDistEq.rfl (standard_agrees d e x k)).trans_le
    (privacy d e (standard d) ε δ (standard_accurate d ε old) safe x k a h)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

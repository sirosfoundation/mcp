-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementProtocol
import Socket.Credential.IncrementExample

/-! # Privacy of both predicates despite failure of old local simulation

This is a finite typed test of the privacy hypotheses alone. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Exchange.Shared
attribute [local instance] Description.msgEq


namespace Example
open OpeningBit

theorem extended_private : both.protocol.Private 0 := by
  simpa only [zero_add] using
    standard_private desc second 0 0 OpeningBit.joint second_private

theorem regression :
    (∀ b : Bool, both.task.relation () (requestTwo b,()) (bothWitness b)) ∧
    (∀ b : Bool, (requestTwo b).pick (0 : Fin 2) (0 : Fin 1) =
      (requestTwo b).pick (1 : Fin 2) (0 : Fin 1)) ∧
    both.protocol.Private 0 ∧
    ∀ s : ProbComp (Unit × Bool), ∃ b : Bool,
      slot.task.relation () statement (opened b) ∧
      1 / 2 ≤ distance (slot.proof.honest () statement (opened b)) s :=
  ⟨eligible,shared,extended_private,worstCase⟩

end Example

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

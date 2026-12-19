-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedCompletenessTransfer

/-! # Rejection caused by a replacement check

The probabilities concern the full honest run, without filtering failures.
Only the retained rejection event has to be compared in the two systems.
The disjoint decomposition itself does not assume independence. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Reliability

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (z : Stmt d) (pk : d.PK) (w : Visible.Witness d)

/-- An extra failure occurs only on a packet whose retained checks pass. -/
noncomputable def additional :=
  Pr{let t ← d.protocol.honest () (z,pk) w}[
    coreRejected d z pk t ∧ ¬ rejected d z (view d t)]

theorem whole_split : whole d z pk w = retained d z w + additional d z pk w := by
  rw [whole,retained,← (baseLaw d z w.1 w.2.2 pk w.2.1).prEvent_eq,prEvent_map,
    additional,prEvent_eq_prEvent_and_add_prEvent_and_not _ _
      (fun t => rejected d z (view d t))]
  refine congrArg₂ (· + ·) (prEvent_congr _ _ _ ?_) (prEvent_congr _ _ _ ?_)
  · intro t
    exact ⟨And.right, fun bad => ⟨fun good => bad good.2,bad⟩⟩
  · intro t
    exact ⟨fun h => ⟨fun good => h.1 ⟨good,not_not.mp h.2⟩,h.2⟩,
      fun h => ⟨fun good => h.1 good.1,h.2⟩⟩

variable (k : Core d)
local notation "new" => (install d k)
local notation "headLaw" => coreSystem d.c k.verify k.prove

/-- Changes to other observables need no charge here. This says nothing
about privacy of those observables. -/
theorem oneSided (key : k.PK) (y : Visible.Witness new) (κ : ℝ≥0∞)
    (shift : retained new z y ≤ retained d z w + κ) :
    whole new z key y ≤ whole d z pk w + κ + additional new z key y := by
  rw [whole_split new z key y]
  exact add_le_add (shift.trans (add_le_add (retained_le d z pk w) le_rfl)) le_rfl

/-- Pointwise transfer using the local core guarantee. -/
theorem oneSidedAt (key : k.PK) (y : Visible.Witness new)
    (ok : (new).task.relation () (z,key) y) (κ δ : ℝ≥0∞)
    (shift : retained new z y ≤ retained d z w + κ)
    (safe : (headLaw).proof.Failure δ) :
    whole new z key y ≤ whole d z pk w + κ + δ := by
  refine (oneSided d z pk w k key y κ shift).trans (add_le_add le_rfl ?_)
  exact (prEvent_mono _ _ _ (fun _ h => h.1)).trans (coreFailure new z key y ok δ safe)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Reliability

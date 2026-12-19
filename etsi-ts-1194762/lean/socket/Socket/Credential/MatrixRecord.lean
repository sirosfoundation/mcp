-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixEdit
import Socket.Credential.MatrixConditional

/-! # An earlier successful vector remains the same through addition -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay Exchange.Shared
variable (d : Description) (e : Extra d)
local notation "D" => (install d e)

/-- Marginal failure suffices for the additive variant even with correlated failures. -/
theorem marginalFailure (F δ : ℝ≥0∞) (old : d.protocol.Failure F)
    (extra : ∀ x pk w, (D).task.relation () (x,pk) w →
      Pr{let q ← (D).protocol.honest () (x,pk) w}[¬ extraPass d e x q] ≤ δ) :
    (D).protocol.Failure (F + δ) := by
  rintro ⟨⟩ ⟨x,pk⟩ w h
  change Reliability.whole D x pk w ≤ _
  erw [rejection_split d e x pk w]
  refine add_le_add (old () _ _ (prior_valid d e x pk w h)) ?_
  exact le_trans (prEvent_mono _ _ _ (fun _ h => h.1)) (extra x pk w h)

/- The successful-log predicate refers to the very same pre-nonce interaction. -/
variable (i : Issue.Issuer (install d e)) (p : Issue.Wallet (install d e) i)

def packetAt (z : Run D i p) : Exchange.Relay.Packet D :=
  (((Issue.sent D i p z).1,key D i p z),(Issue.sent D i p z).2)

def oldRecord (z : Run D i p) (w : PrefixView.Certificate d) : Prop :=
  valid d (dropParams d e z.1) (dropPacket d e (packetAt d e i p z)) w ∧
  w.1 ∈ z.2.1.2.2 ∧ i.allows (key D i p z) w.1 = true ∧
    ∃ tape a, (i.sign z.2.1.1 tape w.1).1 = some a

theorem sameRecord (z : Run D i p) (w : PrefixView.Certificate d) (r : Reading d e)
    (logged : oldRecord d e i p z w)
    (extra : (extraSystem d e).task.relation z.1.1
      (predicateInput (Issue.sent D i p z).1 (0 : Fin (d.P+1)) (Issue.sent D i p z).2.1) r) :
    PrefixView.recorded D i p (z,some (extendAnswer d e w r)) ∨
      Win d.c z.1.1 (addedClashes d e (Issue.sent D i p z).1 w r).head? := by
  rcases attach d e z.1 (packetAt d e i p z) w r logged.1 extra with h|bad
  · exact Or.inl ⟨_,rfl,h,logged.2⟩
  · exact Or.inr bad

theorem forgetRecord (z : Run D i p) (w : PrefixView.Certificate d) (r : Reading d e)
    (good : PrefixView.recorded D i p (z,some (extendAnswer d e w r))) :
    oldRecord d e i p z w := by
  obtain ⟨w',eq,valid,tail⟩ := (Exchange.Relay.Issued.recorded_iff D i p _).mp good
  have E : extendAnswer d e w r = w' := Option.some.inj eq
  subst w'
  exact ⟨⟨⟨valid.1.1,valid.1.2.1,fun j => valid.1.2.2 j.succ⟩,valid.2⟩,tail⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

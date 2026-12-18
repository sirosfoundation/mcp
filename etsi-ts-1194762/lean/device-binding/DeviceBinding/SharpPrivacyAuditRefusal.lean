-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyAuditPublic
import DeviceBinding.SharpCommonSimulated

/-! Fixed-key comparison for the audited two-request client.
A forced signing stop requires no holder admission. Both attempts
and their outcomes remain in the issuer observation. -/

namespace DeviceBinding.SharpDate.Privacy.SameDateShow
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Common.Holder Raw)
    (nonce : ProbComp PluginNonce) (side : Bool) [DecidableEq Address]

theorem forced_display
    (h : ∀ e f, issue p x policy i.raw i.point e = none ∨
      issue p x policy j.raw j.point f = none) :
    display <$> Common.auditReal p d hash cyclic x policy i j nonce side =ᵈ
      (Common.simulatedAt p d hash cyclic x policy i j nonce >>= publicDisplay hash) := by
  rw [Common.auditReal_law,Common.simulatedAt,Common.requests_law]
  simp only [map_bind,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f => ?_
  have off : ((Common.receipts p x policy i j e f).1.isSome &&
      (Common.receipts p x policy i j e f).2.isSome) = false := by
    rcases h e f with miss | miss <;>
      simp [Common.receipts,reply,entry,Common.Holder.ask,miss]
  rw [Common.audit_refused p d hash cyclic x policy i j nonce side e f (h e f),off]
  simp only [Common.simulatePresentation,Bool.false_eq_true,ite_false,map_pure,pure_bind,
    publicDisplay,Option.map,publicCountBit]
  exact EvalDistEq.rfl

theorem admitted_display (setup : Setup p x)
    (left : Common.Cleared p d policy i) (right : Common.Cleared p d policy j) :
    display <$> Common.auditReal p d hash cyclic x policy i j nonce side =ᵈ
      (Common.simulatedAt p d hash cyclic x policy i j nonce >>= publicDisplay hash) := by
  have law := (fixed_bit p d hash cyclic x policy i j nonce side setup left right).map
    (fun v => (observe v.1,v.2))
  rw [Functor.map_map,map_bind] at law
  simp only [display_fill] at law
  exact law.trans ((Common.simulatedAt_law p d hash cyclic x policy i j nonce setup
    left right side).bind_left (publicDisplay hash))

end DeviceBinding.SharpDate.Privacy.SameDateShow

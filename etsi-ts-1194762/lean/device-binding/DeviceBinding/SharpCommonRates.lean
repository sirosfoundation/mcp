-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonSigningRate
import DeviceBinding.SharpCommonAuditClient
import DeviceBinding.SharpCommonReplayRate

/-! Probability of actually returning the three siblings in the
two-enrollment, one-presentation experiment from an empty prior.
No conditioning on successful signing, preparation, or verification. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Replay.HonestRun (hitRate)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem average_audit {A B : Type} (draw : ProbComp A) (next : A → ProbComp B)
    (test : B → Prop) (ε : ℝ≥0∞)
    (law : ∀ a, Pr{let z ← next a}[test z] = ε) :
    Pr{let z ← draw >>= next}[test z] = ε := by
  rw [prEvent_bind_eq_tsum]
  simp_rw [law]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

variable {Raw : Type} [DecidableEq Address]
variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce)

theorem audit_rate (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j) (side : Bool) :
    Pr{let z ← auditReal p d hash cyclic x policy i j nonce side}[Complete z] =
      (1 - fee) ^ 4 * hitRate := by
  rw [auditReal_law,show (1 - fee) ^ 4 = (1 - fee) ^ 2 * (1 - fee) ^ 2 from
    pow_add (1 - fee) 2 2,mul_assoc]
  refine after_both p d x policy i j setup left right _ _ _ ?_ ?_
  · intro e f a b ha hb
    obtain ⟨_,ui,wi⟩ := row_ready p d x policy setup i left e ha
    obtain ⟨_,uj,wj⟩ := row_ready p d x policy setup j right f hb
    rw [audit_issued p d hash cyclic x policy i j nonce side e f a b ha hb ui uj]
    apply average_audit
    intro n
    rw [prEvent_map]
    have ready : Ready p d (choose (signedRow i a) (signedRow j b) side) x := by
      cases side
      · exact wi
      · exact wj
    exact audited_rate p d n hash cyclic _ x ready
  · intro e f fail
    rw [audit_refused p d hash cyclic x policy i j nonce side e f fail]
    simp [Complete]

end DeviceBinding.SharpDate.Honest.Online.Common

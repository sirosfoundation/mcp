-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonAuditRecord
import DeviceBinding.SharpCommonSampleRates

/-! Issuer-sampled recovery on actual signing and replay. No conditioning
on a good key, signing outcome, nonce or release. A completed replay and
a verified explanation for the presenting holder coincide on support. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw) (side : Bool)

def SelectedRecord (z : AuditView Raw) : Prop :=
  ∃ k : BLSScalarˣ, let p := R.parameters k
                    Explained p (s.range p) s.hash k (R.policy p) (holderAt i p) (holderAt j p)
                      (s.nonce p) side z

variable (admission : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
    (distinct : ∀ p, R.Installed p → i.point p ≠ j.point p)
include admission distinct

theorem selected_iff {z} (hz : z ∈ support (sampleAudit s R i j side)) :
    SelectedRecord s R i j side z ↔ Complete z := by
  constructor
  · rintro ⟨k,matchRow⟩
    exact Explained.complete (R.parameters k) _ _ k _ _ _ _ _ matchRow
  · intro done
    rw [sampleAudit_law,mem_support_bind_iff] at hz
    obtain ⟨k,_,hr⟩ := hz
    let p := R.parameters k
    obtain ⟨l,r⟩ := admission p (R.installed k)
    exact ⟨k,(audit_explained p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p)
      (holderAt j p) (s.nonce p) side (R.setup k) l r (distinct p (R.installed k)) hr).mpr done⟩

theorem selected_rate :
    Pr{let z ← sampleAudit s R i j side}[SelectedRecord s R i j side z] =
      (1 - fee) ^ 4 * Replay.HonestRun.hitRate := by
  rw [← sampleAudit_rate s R i j admission side]
  exact prEvent_congr_of_support _ _ _ (fun z hz => selected_iff s R i j side admission distinct hz)

theorem selected_positive :
    0 < Pr{let z ← sampleAudit s R i j side}[SelectedRecord s R i j side z] := by
  rw [selected_rate s R i j side admission distinct]
  exact ENNReal.mul_pos Test.nonzero.ne' Replay.HonestRun.hitRate_pos.ne'

end DeviceBinding.SharpDate.Honest.Online.Common

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecRegisteredPrivacy
import DeviceBinding.SharpVecReplayAttribution

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
variable {L N D : ℕ} {Raw : Type}
variable (R : Registration L N D Raw) (hash : Digest L N D)
    (i j : Config L N D → Holder L Raw)
    (nonce : Config L N D → ProbComp PluginNonce)
    (initial : Config L N D → Table L N D)
    [DecidableEq (Address L N D)]
open Socket.Credential.Session MeasureTheory
open SharpDate.Privacy.Supplied (timeoutFee)
open SharpDate.Privacy.Exact (Charge)
variable (book : Config L N D → Finset FieldWord) (t : ℕ)
variable (left : ∀ p, R.Installed p → Cleared p (R.policy p) (i p))
    (right : ∀ p, R.Installed p → Cleared p (R.policy p) (j p))
include left right

/-- The displayed bit reports actual first-row attribution, but does
not disclose the siblings or the opening. The retained original in
the witness is the one observed with this particular issuer. -/
theorem seen_support (side : Bool) {z}
    (hz : z ∈ support (seen R hash i j nonce initial side)) :
    ∃ (k : BLSScalarˣ) (y : AuditView L N D Raw),
      let p := R.parameters k
      k ∈ support keys ∧
      y ∈ support (auditReal p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p) (initial p) side) ∧
      Privacy.Audit.display y = z ∧
      ((z.2.1 = 0 ∧ z.2.2 = false ∧ ¬ ReachedWith Passed z.1) ∨
       (ReachedWith Passed z.1 ∧ (z.2.1 = 1 ∨ z.2.1 = 4))) ∧
      (z.2.2 = true ↔ Attributed p hash k (R.policy p) (i p) (j p) (nonce p) (initial p) side y) := by
  rw [seen,mem_support_bind_iff] at hz
  obtain ⟨k,hk,hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  let p := R.parameters k
  have hp := R.installed k
  obtain ⟨count,bit⟩ := auditReal_support p hash R.cyclic k (R.policy p) (i p) (j p)
    (nonce p) (initial p) side (R.setup k) (left p hp) (right p hp) hy
  refine ⟨k,y,hk,hy,rfl,?_,Option.isSome_iff_ne_none.trans bit⟩
  rcases count with ⟨zero,empty,stop⟩ | pass
  · exact .inl ⟨zero,by simp [Privacy.Audit.display,empty],stop⟩
  · exact .inr pass

theorem seen_cost_equal_width (side : Bool)
    (same : ∀ p, R.Installed p → Matched p (R.policy p) (i p) (j p))
    (cover : ∀ p, R.Installed p → Privacy.Covers (initial p) (book p))
    (m : ℕ) (width : ∀ p, R.Installed p → (book p).card = m) :
    tv (keepMarkers <$> seen R hash i j nonce initial side)
      (imitation R hash i j nonce initial book t >>= Privacy.Audit.append hash) =
      (1 - fee)^2 * timeoutFee m t := by
  rw [seen_cost R hash i j nonce initial book t left right same cover side]
  simp_rw [fun k => width _ (R.installed k)]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

end DeviceBinding.SharpVec.Honest.Online.Common

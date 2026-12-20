-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecRegistration
import DeviceBinding.SharpVecCommonRate
import DeviceBinding.SharpVecAuditDisplay
import DeviceBinding.SharpVecAuditProjection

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

/-- Draw the issuer once and install all three projections at the resulting
public parameters. Each branch retains the issuer's own signing data.
The choice of which credential to present is absent from both requests. -/
noncomputable def seen (side : Bool) : ProbComp (View L N D Raw × ℕ × Bool) := do
  let k ← keys
  let p := R.parameters k
  Privacy.Audit.display <$> auditReal p hash R.cyclic k (R.policy p) (i p) (j p)
    (nonce p) (initial p) side

theorem seen_project (side : Bool) :
    Prod.fst <$> seen R hash i j nonce initial side =ᵈ (do
      let k ← keys
      let p := R.parameters k
      real p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p) (initial p) side) := by
  rw [seen,map_bind]
  refine EvalDistEq.bind_right _ fun k => ?_
  rw [Functor.map_map]
  let p := R.parameters k
  exact auditReal_project p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p) (initial p) side

variable (left : ∀ p, R.Installed p → Cleared p (R.policy p) (i p))
    (right : ∀ p, R.Installed p → Cleared p (R.policy p) (j p))
include left right

theorem seen_choice (same : ∀ p, R.Installed p → Matched p (R.policy p) (i p) (j p)) :
    seen R hash i j nonce initial false =ᵈ seen R hash i j nonce initial true := by
  unfold seen
  refine EvalDistEq.bind_right _ fun k => ?_
  let p := R.parameters k
  have hp := R.installed k
  exact Privacy.Audit.choice_equal p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p)
    (initial p) (R.setup k) (left p hp) (right p hp) (same p hp)

theorem seen_rates (side : Bool) :
    Pr{let z ← seen R hash i j nonce initial side}[ReachedWith (fun _ => True) z.1] =
      (1 - fee) ^ 2 ∧
    Pr{let z ← seen R hash i j nonce initial side}[ReachedWith Passed z.1] =
      (1 - fee) ^ (N + 3) := by
  have law := seen_project R hash i j nonce initial side
  have exactRate := fun k : BLSScalarˣ =>
    let p := R.parameters k
    live_rates p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p) (initial p)
      (R.setup k) (left p (R.installed k)) (right p (R.installed k)) side
  have aux (test : Privacy.Full L N D → Prop) (cost : ℝ≥0∞)
      (eq : ∀ k : BLSScalarˣ, let p := R.parameters k
        Pr{let z ← real p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p) (initial p) side}[ReachedWith test z] = cost) :
      Pr{let z ← seen R hash i j nonce initial side}[ReachedWith test z.1] = cost := by
    have mapped := law.prEvent_eq (ReachedWith test)
    rw [prEvent_map,prEvent_bind_eq_tsum] at mapped
    rw [mapped]
    simp_rw [eq]
    rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]
  exact ⟨aux _ _ (fun k => (exactRate k).1),aux _ _ (fun k => (exactRate k).2)⟩

end DeviceBinding.SharpVec.Honest.Online.Common

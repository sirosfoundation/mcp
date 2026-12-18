-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecRegisteredShow
import DeviceBinding.SharpVecTimeoutExact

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

/-- The real issuing process is retained. The public simulation of
the presentation is given the two-call success flag and disclosed values. -/
noncomputable def imitation : ProbComp (Capped.Shown L N D Raw) := do
  let k ← keys
  let p := R.parameters k
  Capped.issued p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p) (initial p) (book p) t

noncomputable def genuine (side : Bool) : ProbComp (Capped.Shown L N D Raw) := do
  let k ← keys
  let p := R.parameters k
  Capped.embed <$> real p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p) (initial p) side

def keepMarkers (z : View L N D Raw × ℕ × Bool) : Privacy.Audit.Output L N D Raw :=
  (Capped.embed z.1,some z.2)

variable (left : ∀ p, R.Installed p → Cleared p (R.policy p) (i p))
    (right : ∀ p, R.Installed p → Cleared p (R.policy p) (j p))
include left right

theorem seen_filled (side : Bool) :
    keepMarkers <$> seen R hash i j nonce initial side =ᵈ
      (genuine R hash i j nonce initial side >>= Privacy.Audit.append hash) := by
  rw [seen,genuine,map_bind,bind_assoc]
  refine EvalDistEq.bind_right _ fun k => ?_
  rw [Functor.map_map]
  let p := R.parameters k
  have hp := R.installed k
  exact Privacy.Audit.fill_law p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p) (initial p)
    side (R.setup k) (left p hp) (right p hp)

variable (same : ∀ p, R.Installed p → Matched p (R.policy p) (i p) (j p))
include same

theorem seen_empty (side : Bool) :
    seen R hash i j nonce (fun _ _ => none) side =ᵈ (do
      let k ← keys
      let p := R.parameters k
      let z ← simulatedAt p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p)
      Privacy.Audit.publicDisplay hash z) := by
  rw [seen]
  refine EvalDistEq.bind_right _ fun k => ?_
  let p := R.parameters k
  have hp := R.installed k
  exact Privacy.Audit.simulated_empty p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p)
    side (R.setup k) (left p hp) (right p hp) (same p hp)

variable (cover : ∀ p, R.Installed p → Privacy.Covers (initial p) (book p))
include cover

local notation "Sim" => imitation R hash i j nonce initial book t
local notation "RealAt" => genuine R hash i j nonce initial

theorem seen_charge (side : Bool) : Charge Capped.timedOut Sim (RealAt side) := by
  refine Charge.bind keys _ _ fun k => ?_
  let p := R.parameters k
  have hp := R.installed k
  exact Capped.charge p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p) (initial p) (book p) t
    (R.setup k) (left p hp) (cover p hp) (right p hp) side (same p hp)

/-- Even when the prior and the number of covered replies vary with
the installed key, adding both replay markers preserves the exact cost. -/
theorem seen_cost (side : Bool) :
    tv (keepMarkers <$> seen R hash i j nonce initial side) (Sim >>= Privacy.Audit.append hash) =
      ∑' k : BLSScalarˣ, Pr{let z ← keys}[z = k] * ((1 - fee)^2 * timeoutFee (book (R.parameters k)).card t) := by
  have h := seen_charge R hash i j nonce initial book t left right same cover side
  rw [SharpDate.Honest.Online.Common.Prior.augment_law (Privacy.Audit.append hash) Prod.fst
    (Privacy.Audit.append_fst hash) (seen_filled R hash i j nonce initial left right side) Sim]
  let : MeasurableSpace (Capped.Shown L N D Raw) := ⊤
  rw [tv,measureETVDist_comm,← tv,h.exact_tv,imitation,prEvent_bind_eq_tsum]
  refine tsum_congr fun k => ?_
  let p := R.parameters k
  have hp := R.installed k
  rw [Capped.rate p hash R.cyclic k (R.policy p) (i p) (j p) (nonce p) (initial p) (book p) t
    (R.setup k) (left p hp) (cover p hp) (right p hp)]

end DeviceBinding.SharpVec.Honest.Online.Common

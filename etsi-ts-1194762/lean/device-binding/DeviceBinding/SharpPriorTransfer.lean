-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorTwoRequests
import DeviceBinding.SharpPriorDetect
import DeviceBinding.SharpPrivacyExact
import DeviceBinding.SharpEligibilityScope

/-! When both requests are admissible at every installed key, the contact probability for two signing attempts and one showing is the single-request contact probability times the success rate of the additional signing call. The single-request distance is to its specific suppressing simulator. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Eligibility (all_keys)
open Privacy.Sampled (realAt)
open Privacy.Exact (contact detected)
variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)
variable (admit : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
local notation "O" => sampled s R i j
local notation "D" => tv (Privacy.Sampled.real s R i) (Privacy.Sampled.simulated s R)
include admit

theorem single_contact (k : BLSScalarˣ) :
    Pr{let z ← atKey s R i j false k}[Touched s.hash z] =
      Pr{let z ← realAt s R i k}[detected s z] * (1 - fee) := by
  let p := R.parameters k
  let d := s.range p
  let prior := s.prior p
  let h := holderAt i p
  let g := holderAt j p
  have cyc : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1) := R.cyclic
  obtain ⟨hl,hr⟩ := admit p (R.installed k)
  let test := contact p d s.hash prior
  have skip : ¬ test (Privacy.refusal prior) := by simp [test,contact,Privacy.refusal]
  have pay := extra p d s.hash cyc k (R.policy p) h g (s.nonce p) prior
    (R.setup k) hl hr test skip
  rw [Privacy.Sampled.realAt,prEvent_map]
  refine Eq.trans ?_ pay
  exact prEvent_congr_of_support _ _ _
    (fun z hz => at_key p d s.hash cyc k (R.policy p) h g (s.nonce p) prior false hz)

theorem extra_contact (side : Bool) :
    Pr{let z ← O side}[Touched s.hash z] = D * (1 - fee) := by
  have both := (all_keys s R i j admit).1
  have change_side : O side =ᵈ O false := by
    cases side
    · exact EvalDistEq.rfl
    · exact (ordinary s R i j both).symm
  rw [change_side.prEvent_eq,
    (Privacy.Exact.one_show s R i (fun p hp => (admit p hp).1)).exact_tv,
    sampled_law,Privacy.Sampled.real_law]
  exact scaled_bind keys _ _ _ _ _ (single_contact s R i j admit)

theorem extra_rate (side : Bool) :
    Pr{let z ← sampleAudit s R i j side}[FirstMatch s R i j side z] =
      ((1 - fee) ^ 4 - D * (1 - fee)) * Replay.HonestRun.hitRate := by
  obtain ⟨both,hm⟩ := all_keys s R i j admit
  rw [touched_rate s R i j both side,hm,one_mul,extra_contact s R i j admit side]

end DeviceBinding.SharpDate.Honest.Online.Common.Prior

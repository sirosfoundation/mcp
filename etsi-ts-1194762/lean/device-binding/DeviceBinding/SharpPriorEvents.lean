-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorSampleRate
import DeviceBinding.SharpPriorMatch

/-! First matching record in the actual two-request experiment. These are joint probabilities, without conditioning on a successful issuance or selected transcript. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display auditObserve IssuerView)
open Eligibility (AdmittedWhenSignable BothSignable forced mass)
variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)
local notation "T" => sampleAudit s R i j
variable (ok : AdmittedWhenSignable R i j s)
open Privacy.SameDateShow.Prior (publicDisplay)
local notation "O" => sampled s R i j
local notation "F" => FreshView (Raw := Raw) s.hash
include ok

theorem matched (side : Bool) :
    Pr{let z ← T side}[FirstMatch s R i j side z] =
      Pr{let z ← O side}[F z] * Replay.HonestRun.hitRate := by
  refine Eq.trans ?_ (rates s R i j ok side).2.2
  exact prEvent_congr_of_support _ _ _ (fun z hz => first_iff s R i j ok side hz)

theorem positive_iff (side : Bool) :
    (∃ z ∈ support (T side), FirstMatch s R i j side z) ↔
      ∃ z ∈ support (O side), F z := by
  rw [← prEvent_pos_iff,← prEvent_pos_iff,matched s R i j ok side]
  exact ⟨fun h => pos_iff_ne_zero.mpr (fun n => h.ne' (by rw [n,zero_mul])),
    fun h => ENNReal.mul_pos h.ne' Replay.HonestRun.hitRate_pos.ne'⟩

theorem visible (side : Bool) (test : IssuerView Raw → ℕ → Prop) :
    Pr{let z ← T side}[test (auditObserve z) z.2.2 ∧ FirstMatch s R i j side z] =
      Pr{let z ← O side >>= publicDisplay s.hash}[test z.1 z.2.1 ∧ z.2.2 = true] := by
  rw [← (display_law s R i j ok side).prEvent_eq,prEvent_map]
  apply prEvent_congr_of_support
  intro z hz
  exact and_congr_right (fun _ => (bit s R i j ok side hz).symm)

theorem observations (test : IssuerView Raw → ℕ → Prop) :
    Pr{let z ← T false}[test (auditObserve z) z.2.2 ∧ FirstMatch s R i j false z] =
      Pr{let z ← T true}[test (auditObserve z) z.2.2 ∧ FirstMatch s R i j true z] := by
  rw [visible s R i j ok false,visible s R i j ok true]
  have same := (display_law s R i j ok false).symm.trans
    ((choices s R i j ok).trans (display_law s R i j ok true))
  exact same.prEvent_eq _

theorem missed (side : Bool) :
    Pr{let z ← T side}[ReachedWith Passed z.1 ∧ ¬ FirstMatch s R i j side z] =
      mass R i j * (1 - fee) ^ 4 - Pr{let z ← O side}[F z] * Replay.HonestRun.hitRate := by
  have yes := (rates s R i j ok side).2.1
  have both : Pr{let z ← T side}[ReachedWith Passed z.1 ∧ FirstMatch s R i j side z] =
      Pr{let z ← O side}[F z] * Replay.HonestRun.hitRate := by
    refine Eq.trans ?_ (matched s R i j ok side)
    exact prEvent_congr _ _ _ (fun z =>
      ⟨And.right,fun hr => ⟨(FirstMatch.implies s R i j side hr).2,hr⟩⟩)
  have part := prEvent_eq_prEvent_and_add_prEvent_and_not (T side)
    (fun z => ReachedWith Passed z.1) (FirstMatch s R i j side)
  rw [← both,← yes,part,ENNReal.add_sub_cancel_left (prEvent_ne_top _)]

end DeviceBinding.SharpDate.Honest.Online.Common.Prior

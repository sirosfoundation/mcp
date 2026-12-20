-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonFirstMatch
import DeviceBinding.SharpCommonSampleRates
import DeviceBinding.SharpCommonAuditCost
import DeviceBinding.SharpCommonSimulated
import DeviceBinding.SharpPrivacyAuditPublic

/-! One presentation simulator after a real two-request signing history.
The returned bit can be sampled from public data. It measures the exact
credential recovery and deterministic first match for these honest runs,
including repeated pairs and pairs with the same holder or value. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (IssuerView auditObserve display publicDisplay)
variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)
local notation "T" => sampleAudit s R i j
variable (admission : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
variable (empty : ∀ p, R.Installed p → s.prior p = fun _ => none)
local notation "Sim" => (simulated s R i j >>= publicDisplay s.hash)
include admission

theorem first_bit (side : Bool) {z} (hz : z ∈ support (T side)) :
    (display z).2.2 = true ↔ FirstMatch s R i j side z :=
  (Privacy.SameDateShow.display_iff z).trans (first_iff s R i j admission side hz).symm

theorem first_rate (side : Bool) :
    Pr{let z ← T side}[FirstMatch s R i j side z] = (1 - fee) ^ 4 * Replay.HonestRun.hitRate := by
  refine Eq.trans ?_ (sampleAudit_rate s R i j admission side)
  exact prEvent_congr_of_support _ _ _ (fun z hz => first_iff s R i j admission side hz)

include empty

theorem first_display (side : Bool) :
    display <$> T side =ᵈ Sim :=
  (Privacy.SameDateShow.display_law s R i j admission empty side).trans
    ((simulated_law s R i j admission empty side).bind_left (publicDisplay s.hash))

theorem first_test (side : Bool) (test : IssuerView Raw → ℕ → Prop) :
    Pr{let z ← T side}[test (auditObserve z) z.2.2 ∧ FirstMatch s R i j side z] =
      Pr{let z ← Sim}[test z.1 z.2.1 ∧ z.2.2 = true] := by
  rw [← (first_display s R i j admission empty side).prEvent_eq,prEvent_map]
  apply prEvent_congr_of_support
  intro z hz
  exact and_congr_right (fun _ => (first_bit s R i j admission side hz).symm)

theorem first_acceptance (side : Bool) :
    Pr{let z ← T side}[ReachedWith (fun _ => True) z.1] = (1 - fee) ^ 2 ∧
    Pr{let z ← T side}[ReachedWith Passed z.1] = (1 - fee) ^ 4 := by
  have law := sampleAudit_project s R i j side empty
  obtain ⟨two,yes⟩ := sampled_rates side s R i j admission
  rw [← law.prEvent_eq,prEvent_map] at two yes
  exact ⟨two,yes⟩

theorem first_miss (side : Bool) :
    Pr{let z ← T side}[ReachedWith Passed z.1 ∧ ¬ FirstMatch s R i j side z] =
      (1 - fee) ^ 4 - (1 - fee) ^ 4 * Replay.HonestRun.hitRate := by
  have yes := (first_acceptance s R i j admission empty side).2
  have both : Pr{let z ← T side}[ReachedWith Passed z.1 ∧ FirstMatch s R i j side z] =
      (1 - fee) ^ 4 * Replay.HonestRun.hitRate := by
    refine Eq.trans ?_ (first_rate s R i j admission side)
    exact prEvent_congr _ _ _ (fun z =>
      ⟨And.right,fun hr => ⟨(FirstMatch.implies s R i j side hr).2,hr⟩⟩)
  have part := prEvent_eq_prEvent_and_add_prEvent_and_not (T side)
    (fun z => ReachedWith Passed z.1) (FirstMatch s R i j side)
  rw [← both,← yes,part,ENNReal.add_sub_cancel_left (prEvent_ne_top _)]

end DeviceBinding.SharpDate.Honest.Online.Common

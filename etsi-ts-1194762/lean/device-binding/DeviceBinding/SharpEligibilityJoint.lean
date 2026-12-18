-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpEligibilityScope
import DeviceBinding.SharpEligibilitySupport
import DeviceBinding.SharpEligibilityRates

/-! Two actual signing attempts and one empty-table showing. Forced refusals stay in the issuer view. Both holders must meet the wallet hypotheses at every key where both requests can be signed. A positive mass of such keys is needed only for a successful example. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display publicDisplay IssuerView auditObserve)
variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)
local notation "T" => sampleAudit s R i j
variable (ok : AdmittedWhenSignable R i j s)
local notation "Sim" => (simulated s R i j >>= publicDisplay s.hash)
include ok

theorem matched (side : Bool) :
    Pr{let z ← T side}[FirstMatch s R i j side z] =
      mass R i j * ((1 - fee) ^ 4 * Replay.HonestRun.hitRate) := by
  refine Eq.trans ?_ (rates s R i j ok side).2.2
  exact prEvent_congr_of_support _ _ _ (fun z hz => (supported s R i j ok side hz).1)

theorem positive_iff (side : Bool) :
    (∃ z ∈ support (T side), FirstMatch s R i j side z) ↔ 0 < mass R i j := by
  rw [← prEvent_pos_iff,matched s R i j ok side]
  constructor
  · intro h
    exact pos_iff_ne_zero.mpr (fun n => h.ne' (by rw [n,zero_mul]))
  · intro h
    refine ENNReal.mul_pos h.ne'
      (ENNReal.mul_pos (pow_ne_zero _ (ne_of_gt ?_)) Replay.HonestRun.hitRate_pos.ne').ne'
    rw [tsub_pos_iff_lt,fee,ENNReal.inv_lt_one]
    exact_mod_cast (by decide : 1 < blsOrder)

theorem bit (side : Bool) {z} (hz : z ∈ support (T side)) :
    (display z).2.2 = true ↔ FirstMatch s R i j side z :=
  (Privacy.SameDateShow.display_iff z).trans (supported s R i j ok side hz).1.symm

theorem visible (side : Bool) (test : IssuerView Raw → ℕ → Prop) :
    Pr{let z ← T side}[test (auditObserve z) z.2.2 ∧ FirstMatch s R i j side z] =
      Pr{let z ← Sim}[test z.1 z.2.1 ∧ z.2.2 = true] := by
  rw [← (display_law s R i j ok side).prEvent_eq,prEvent_map]
  apply prEvent_congr_of_support
  intro z hz
  exact and_congr_right (fun _ => (bit s R i j ok side hz).symm)

theorem joint :
    (∀ side p, IsQueryBoundP (registeredAudit s R i j side p) (fun t => t.isRight = true) 2) ∧
    (display <$> T false =ᵈ display <$> T true) ∧
    ∀ side,
      (display <$> T side =ᵈ Sim) ∧
      (∀ test : IssuerView Raw → ℕ → Prop,
        Pr{let z ← T side}[test (auditObserve z) z.2.2 ∧ FirstMatch s R i j side z] =
        Pr{let z ← Sim}[test z.1 z.2.1 ∧ z.2.2 = true]) ∧
      (∀ z ∈ support (T side), ((display z).2.2 = true ↔ FirstMatch s R i j side z) ∧
        (z.2.2 = 4 ↔ ReachedWith Passed z.1) ∧ (z.2.2 = 0 ↔ ¬ ReachedWith Passed z.1)) ∧
      Pr{let z ← T side}[ReachedWith (fun _ => True) z.1] = mass R i j * (1 - fee) ^ 2 ∧
      Pr{let z ← T side}[ReachedWith Passed z.1] = mass R i j * (1 - fee) ^ 4 ∧
      Pr{let z ← T side}[FirstMatch s R i j side z] =
        mass R i j * ((1 - fee) ^ 4 * Replay.HonestRun.hitRate) ∧
      completeRuns (T side) (fun z => z.2.2) = 4 * (mass R i j * (1 - fee) ^ 4) ∧
      ((∃ z ∈ support (T side), FirstMatch s R i j side z) ↔ 0 < mass R i j) := by
  have law := display_law s R i j ok
  refine ⟨registeredAudit_calls s R i j,(law false).trans (law true).symm,fun side => ?_⟩
  obtain ⟨reach,accept,_⟩ := rates s R i j ok side
  refine ⟨law side,visible s R i j ok side,
    fun z hz => ⟨bit s R i j ok side hz,(supported s R i j ok side hz).2⟩,
    reach,accept,matched s R i j ok side,?_,positive_iff s R i j ok side⟩
  rw [mean s R i j ok side,accept]

end DeviceBinding.SharpDate.Honest.Online.Common.Eligibility

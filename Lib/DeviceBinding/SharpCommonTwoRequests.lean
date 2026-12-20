-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonFirstLaw

/-! Two genuine requests, one honest showing, fresh logical cache.
No restriction relating the two holders, signed values or raw messages.
The common simulation runs the real signer before simulating only the
showing, then attaches the count and one result bit from public data.
This theorem is for admitted holders. It supplies no security estimate
for an adversarial prover or for any signature primitive. -/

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
include empty

theorem two_requests :
    (∀ side p, IsQueryBoundP (registeredAudit s R i j side p) (fun t => t.isRight = true) 2) ∧
    (display <$> T false =ᵈ display <$> T true) ∧
    ∀ side,
      (display <$> T side =ᵈ Sim) ∧
      (∀ test : IssuerView Raw → ℕ → Prop,
        Pr{let z ← T side}[test (auditObserve z) z.2.2 ∧ FirstMatch s R i j side z] =
        Pr{let z ← Sim}[test z.1 z.2.1 ∧ z.2.2 = true]) ∧
      (∀ z ∈ support (T side),
        ((display z).2.2 = true ↔ FirstMatch s R i j side z) ∧
        (z.2.2 = 4 ↔ ReachedWith Passed z.1) ∧ (z.2.2 = 0 ↔ ¬ ReachedWith Passed z.1)) ∧
      Pr{let z ← T side}[ReachedWith (fun _ => True) z.1] = (1 - fee) ^ 2 ∧
      Pr{let z ← T side}[ReachedWith Passed z.1] = (1 - fee) ^ 4 ∧
      Pr{let z ← T side}[FirstMatch s R i j side z] = (1 - fee) ^ 4 * Replay.HonestRun.hitRate ∧
      Pr{let z ← T side}[ReachedWith Passed z.1 ∧ ¬ FirstMatch s R i j side z] =
        (1 - fee) ^ 4 - (1 - fee) ^ 4 * Replay.HonestRun.hitRate ∧
      completeRuns (T side) (fun z => z.2.2) = 4 * (1 - fee) ^ 4 ∧
      ∃ z ∈ support (T side), FirstMatch s R i j side z := by
  have one := first_display s R i j admission empty
  refine ⟨registeredAudit_calls s R i j,(one false).trans (one true).symm,fun side => ?_⟩
  have rates := first_acceptance s R i j admission empty side
  refine ⟨one side,first_test s R i j admission empty side,
    fun z hz => ⟨first_bit s R i j admission side hz,sampleAudit_count_iff s R i j side admission hz⟩,
    rates.1,rates.2,first_rate s R i j admission side,first_miss s R i j admission empty side,
    sampleAudit_mean s R i j side admission,?_⟩
  apply (prEvent_pos_iff (T side) (FirstMatch s R i j side)).mp
  rw [first_rate s R i j admission side]
  refine ENNReal.mul_pos (pow_ne_zero _ (ne_of_gt ?_)) Replay.HonestRun.hitRate_pos.ne'
  rw [tsub_pos_iff_lt,fee,ENNReal.inv_lt_one]
  exact_mod_cast (by decide : 1 < blsOrder)

end DeviceBinding.SharpDate.Honest.Online.Common

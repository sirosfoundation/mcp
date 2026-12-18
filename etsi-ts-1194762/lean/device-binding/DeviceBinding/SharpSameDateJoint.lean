-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpSameDateObservation

/-! One unfiltered, issuer-sampled application. The two requests and
the signing history are common to both choices. The shown credential has
one hidden value. The observer may also learn the replay count and the
verified return bit, but never sees the private outputs. The model uses
a fresh logical table, deliberately related bases and a keyed verifier. -/

namespace DeviceBinding.SharpDate.Honest.Online.SameDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display auditObserve IssuerView)

variable (b : Fixture.Basis) (hash : Digest) (nonce : Parameters → ProbComp PluginNonce)
    [DecidableEq Address]
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b
local notation "S" => Common.Test.scope hash nonce (fun _ _ => none)
local notation "T" => Common.sampleAudit S R I (other b)

theorem joint :
    (∀ side p, IsQueryBoundP (Common.registeredAudit S R I (other b) side p)
      (fun t => t.isRight = true) 2) ∧
    (display <$> T false =ᵈ display <$> T true) ∧
    (∀ test : IssuerView ℕ → ℕ → Prop,
      Pr{let z ← T false}[test (auditObserve z) z.2.2 ∧ Recovered b S false z] =
      Pr{let z ← T true}[test (auditObserve z) z.2.2 ∧ Recovered b S true z]) ∧
    ∀ side,
      (∀ z ∈ support (T side), (display z).2.2 = true ↔ Recovered b S side z) ∧
      Pr{let z ← T side}[Common.ReachedWith (fun _ => True) z.1] = (1 - fee) ^ 2 ∧
      Pr{let z ← T side}[Common.ReachedWith Common.Passed z.1] = (1 - fee) ^ 4 ∧
      Pr{let z ← T side}[Recovered b S side z] = (1 - fee) ^ 4 * Replay.HonestRun.hitRate ∧
      Pr{let z ← T side}[Common.ReachedWith Common.Passed z.1 ∧ ¬ Recovered b S side z] =
        (1 - fee) ^ 4 - (1 - fee) ^ 4 * Replay.HonestRun.hitRate ∧
      ∃ z ∈ support (T side), Recovered b S side z := by
  have hs : ∀ p, (S).range p = Fixture.request := fun _ => rfl
  have clear : ∀ p, (R).Installed p → (S).prior p = fun _ => none := fun _ _ => rfl
  refine ⟨Common.registeredAudit_calls S R I (other b),
    Privacy.SameDateShow.issuer_bit b S hs clear,selected_test b S hs clear,fun side => ?_⟩
  have rates := Privacy.SameDateShow.audit_sampled_rates b S hs clear side
  exact ⟨fun _ hz => private_bit b S hs side hz,rates.1,rates.2,recovered_rate b S hs side,
    accepted_miss b S hs clear side,recovered_witnessed b S hs side⟩

end DeviceBinding.SharpDate.Honest.Online.SameDate

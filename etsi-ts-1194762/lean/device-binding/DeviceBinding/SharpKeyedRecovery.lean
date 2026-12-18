-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpKeyedClients
import DeviceBinding.SharpReplayForward

/-! Fixed issuer, one typed domain. No probability is assumed for issuer,
base or binding events. All four report projections run with signing
access before the nonce. Replay never receives the issuer's private log. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest.Online OracleComp OracleSpec ENNReal

variable {Msg St N : Type} (p : Parameters) (d : Request) (hash : Digest)
    (x : BLSScalar) (policy : Honest.Policy Msg) [DecidableEq Address]
    (client : Client Msg St) [SampleableType N] (encode : N → PluginNonce)
    (P : St → N → Replay.Prover) (q₂ : ℕ)

local notation "I" => start p x policy client
local notation "O" => Replay.prefixOriginal p d hash (I) encode P

local notation "T" => Replay.prefixTrial p d hash (I) encode P q₂

def output (d : Request) (hash : Digest) (encode : N → PluginNonce)
    (params : Parameters) (nonce : N) (r : Replay.Saved) : Option Report :=
  submit params d (encode nonce) hash r

noncomputable def reporter : ClientFor Msg :=
  Replay.attack d hash client encode P q₂ (output d hash encode)

local notation "A" => reporter d hash client encode P q₂

theorem reporter_law :
    challenge p x policy A = returned p d hash encode <$> T :=
  Replay.attack_law p d hash x policy client encode P q₂ (output d hash encode)

theorem reporter_budget (s : ℕ)
    (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    IsQueryBoundP ((A) p) (fun t => t.isRight = true) s :=
  Replay.attack_calls p d hash client encode P q₂ (output d hash encode) s hs

variable [Fintype N]

noncomputable def allowance (p : Parameters) (x : BLSScalar)
    (policy : Honest.Policy Msg) (alg : ClientFor Msg)
    (nonceCount q₁ q₂ : ℕ) : ℝ≥0∞ :=
  ((q₁ : ℝ≥0∞) / nonceCount + Replay.loss q₂) +
    (keyAdv p x policy alg + (zeroAdv p x policy alg +
      (relationAdv p x policy alg + authAdv p x policy alg)))

/-- The probability includes the real pre-nonce signing interaction,
refusals, cache and original execution. A successful recovery uses the
first matching holder/value row. The original signature may differ.
The two probability bounds use the same four provider clients. -/
theorem recovery (nonzero : p.pg.Y1 ≠ 0)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    (Replay.project <$> T =ᵈ O) ∧
    (∀ r ∈ support T, Replay.History p x policy client s r.1.1) ∧
    Pr{let r ← T}[missed p d hash x policy encode r] ≤
      allowance p x policy A (Fintype.card N) q₁ q₂ ∧
    Pr{let z ← O}[unsupported p d hash x policy encode z] ≤
      allowance p x policy A (Fintype.card N) q₁ q₂ ∧
    expRuns T ≤ (q₂ : ℝ≥0∞) + 7 ∧
    (∀ {U : Type} (f : Option Report → U),
      IsQueryBoundP (projectClient A f p) (fun t => t.isRight = true) s) := by
  obtain ⟨law,hist,fee,cost⟩ :=
    Replay.online_replay p d hash x policy client encode P q₂ inj q₁ hq bound s hs
  have pay := accounting p d hash x policy encode nonzero T O A _ law
    (fun r hr => (hist r hr).1.1) fee (reporter_law p d hash x policy client encode P q₂)
  rw [advantage_eq] at pay
  exact ⟨law, fun r hr => (hist r hr).1, pay.1, pay.2, cost,
    fun f => project_calls p A f s (reporter_budget p d hash client encode P q₂ s hs)⟩

end DeviceBinding.SharpDate.Keyed

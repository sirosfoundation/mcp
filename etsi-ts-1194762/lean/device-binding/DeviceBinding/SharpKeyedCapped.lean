-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpKeyedRecovery
import DeviceBinding.SharpReplayBounded

/-! The cutoff is operational on the extractor and the challenger's
four projected clients. Every signing call precedes the nonce. -/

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

variable (t : ℕ)
local notation "T" => Replay.cappedPrefix p d hash (I) encode P q₂ t

noncomputable def limited : ClientFor Msg :=
  Replay.cappedAttack d hash client encode P q₂ t (output d hash encode)

local notation "A" => limited d hash client encode P q₂ t

theorem limited_law :
    challenge p x policy A = returned p d hash encode <$> T :=
  Replay.cappedAttack_law p d hash x policy client encode P q₂ t (output d hash encode)

theorem limited_budget (s : ℕ)
    (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s) :
    IsQueryBoundP ((A) p) (fun u => u.isRight = true) s :=
  Replay.cappedAttack_calls p d hash client encode P q₂ t (output d hash encode) s hs

/-- The allowed reductions use the limited programs. Only one tail is
needed for a failure on the original, regardless of which test applies. -/
theorem recoveryCapped [Fintype N] (nonzero : p.pg.Y1 ≠ 0)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    (Replay.project <$> T =ᵈ O) ∧
    (∀ r ∈ support T, Replay.History p x policy client s r.1.1) ∧
    Pr{let r ← T}[missed p d hash x policy encode r] ≤
      allowance p x policy A (Fintype.card N) q₁ q₂ + Replay.tail q₂ t ∧
    Pr{let z ← O}[unsupported p d hash x policy encode z] ≤
      allowance p x policy A (Fintype.card N) q₁ q₂ + Replay.tail q₂ t ∧
    (∀ r ∈ support T, r.2 ≤ t+1) ∧
    (∀ {U : Type} (f : Option Report → U),
      IsQueryBoundP (projectClient A f p) (fun u => u.isRight = true) s) := by
  obtain ⟨law,hist,fee,cost⟩ :=
    Replay.online_capped p d hash x policy client encode P q₂ t inj q₁ hq bound s hs
  have pay := accounting p d hash x policy encode nonzero T O A _ law
    (fun r hr => (hist r hr).1.1) fee (limited_law p d hash x policy client encode P q₂ t)
  rw [add_right_comm _ (Replay.tail q₂ t),advantage_eq] at pay
  exact ⟨law, fun r hr => (hist r hr).1, pay.1, pay.2, cost,
    fun f => project_calls p A f s (limited_budget p d hash client encode P q₂ t s hs)⟩

end DeviceBinding.SharpDate.Keyed

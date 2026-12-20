-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayBudget
import DeviceBinding.SharpReplayFibre
import DeviceBinding.SharpReplayNonce

/-! Accounting for the 32-octet profile with uniform raw (384-bit)
logical words. The event concerns missing native pairs. The formula
is not an unforgeability or deployment security estimate. The allowance
charges the full permitted prefix and per-run logical query maxima.
Only the prefix contains signing queries. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

open Honest.Online
variable (p : Parameters) (d : Request) (hash : Digest)
  {Msg St : Type} (x : BLSScalar) (policy : Honest.Policy Msg) [DecidableEq Address]
  (client : Client Msg St) (P : St → Nonce32 → Prover) (q₁ q₂ s : ℕ)
local notation "I" => start p x policy client
local notation "PT" => prefixTrial p d hash (I) nonce32 P q₂
local notation "PO" => prefixOriginal p d hash (I) nonce32 P
local notation "Base" => (q₁ : ℝ≥0∞) / 2^256 + ((q₂ : ℝ≥0∞)+6) * scalarFee

theorem online32
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun u => u.isRight = true) q₂)
    (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s) :
    (project <$> PT =ᵈ PO) ∧
    (∀ r ∈ support PT, History p x policy client s r.1.1 ∧
      ∀ a, r.1.2.2.2 = some a → Native p d (nonce32 r.1.2.1) hash r.1.2.2.1.1 a) ∧
    Pr{let r ← PT}[
      Accepted p d (nonce32 r.1.2.1) hash x r.1.2.2.1 ∧
        ¬ Found p d (nonce32 r.1.2.1) hash r.1.2.2.1 r.1.2.2.2] ≤ Base ∧
    expRuns PT ≤ (q₂ : ℝ≥0∞)+7 ∧
    expAllowance q₁ q₂ PT ≤ q₁ + ((q₂ : ℝ≥0∞)+6)*(q₂+7) := by
  obtain ⟨law,history,miss,cost⟩ :=
    online_replay p d hash x policy client nonce32 P q₂ nonce_inj q₁ hq bound s hs
  refine ⟨law,history,?_,cost,?_⟩
  · simpa only [Nonce32,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,factor_loss] using miss
  · rw [exp_allowance]
    exact add_le_add le_rfl (mul_le_mul' le_rfl cost)

variable (t : ℕ)
local notation "PC" => cappedPrefix p d hash (I) nonce32 P q₂ t

theorem capped32
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun u => u.isRight = true) q₂)
    (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s) :
    (project <$> PC =ᵈ PO) ∧
    (∀ r ∈ support PC, History p x policy client s r.1.1 ∧
      ∀ a, r.1.2.2.2 = some a → Native p d (nonce32 r.1.2.1) hash r.1.2.2.1.1 a) ∧
    Pr{let r ← PC}[
      Accepted p d (nonce32 r.1.2.1) hash x r.1.2.2.1 ∧
        ¬ Found p d (nonce32 r.1.2.1) hash r.1.2.2.1 r.1.2.2.2] ≤ Base + tail q₂ t ∧
    ∀ r ∈ support PC, r.2 ≤ t+1 ∧ allowance q₁ q₂ r.2 ≤ q₁ + (q₂+6)*(t+1) := by
  obtain ⟨law,history,miss,cost⟩ :=
    online_capped p d hash x policy client nonce32 P q₂ t nonce_inj q₁ hq bound s hs
  refine ⟨law,history,?_,fun r h => ⟨cost r h, Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (cost r h)) _⟩⟩
  simpa only [Nonce32,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,factor_loss] using miss

end DeviceBinding.SharpDate.Replay

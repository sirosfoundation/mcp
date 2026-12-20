-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpKeyedCapped
import DeviceBinding.SharpHonestRegistration

/-! Fix the registration recipe, strategy and limits before the issuer draw.
A strategy may inspect the entire public registration. Its continuation can
use earlier private state but receives no secret issuer scalar or log. -/

namespace DeviceBinding.SharpDate.Keyed.Sample
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest.Online OracleComp OracleSpec ENNReal

variable {Msg St N : Type}

structure Strategy (Msg St N : Type) where
  client : Client Msg St
  request : Parameters → Request
  hash : Digest
  nonce : Parameters → N → PluginNonce
  prover : Parameters → St → N → Replay.Prover

structure Budgets (R : Registration Msg) (V : Strategy Msg St N) (q₁ q₂ s : ℕ) : Prop where
  injective : ∀ p, R.Installed p → Function.Injective (V.nonce p)
  prior : ∀ p, R.Installed p → IsQueryBoundP (V.client p) (· matches .inl (.inr _)) q₁
  phase : ∀ p, R.Installed p → ∀ st n,
    IsQueryBoundP (V.prover p st n) (fun u => u.isRight = true) q₂
  signs : ∀ p, R.Installed p → IsQueryBoundP (V.client p) (fun u => u.isRight = true) s


variable (R : Registration Msg) (V : Strategy Msg St N)
    [DecidableEq Address] [SampleableType N] (q₂ : ℕ) (limit : Option ℕ)

/-- The selected client is a single program on public parameters. -/
noncomputable def reporterAt (p : Parameters) :
    OracleComp (SignerSpec Msg) (Option Report) :=
  match limit with
  | none => reporter (V.request p) V.hash V.client (V.nonce p) (V.prover p) q₂ p
  | some t => limited (V.request p) V.hash V.client (V.nonce p) (V.prover p) q₂ t p

theorem calls (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s) (p : Parameters) (hp : R.Installed p) :
    IsQueryBoundP (reporterAt V q₂ limit p) (fun u => u.isRight = true) s := by
  cases limit with
  | none => exact reporter_budget p _ _ _ _ _ _ _ (h.signs p hp)
  | some t => exact limited_budget p _ _ _ _ _ _ t _ (h.signs p hp)

variable (k : BLSScalarˣ)
local notation "pk" => R.parameters k
local notation "pre" => start (pk) k (R.policy (pk)) V.client
local notation "ask" => V.request (pk)
local notation "enc" => V.nonce (pk)
local notation "prv" => V.prover (pk)

noncomputable def baseline : ProbComp (Original Msg N) :=
  Replay.prefixOriginal (pk) (ask) V.hash (pre) (enc) (prv)

noncomputable def run : ProbComp (Run Msg N) :=
  match limit with
  | none => Replay.prefixTrial (pk) (ask) V.hash (pre) (enc) (prv) q₂
  | some t => Replay.cappedPrefix (pk) (ask) V.hash (pre) (enc) (prv) q₂ t

noncomputable def cost (q₂ : ℕ) (limit : Option ℕ) (Q : ProbComp (Run Msg N)) : Prop :=
  match limit with
  | none => expRuns Q ≤ (q₂ : ℝ≥0∞) + 7
  | some t => ∀ z ∈ support Q, z.2 ≤ t+1

noncomputable def fee (size q₁ q₂ : ℕ) (limit : Option ℕ) : ℝ≥0∞ :=
  ((q₁ : ℝ≥0∞) / size + Replay.loss q₂) +
    match limit with
    | none => 0
    | some t => Replay.tail q₂ t

local notation "T" => run R V q₂ limit k
local notation "submission" => returned (pk) (ask) V.hash (enc)

theorem forward :
    challenge (pk) k (R.policy (pk)) (reporterAt V q₂ limit) = (submission) <$> T := by
  cases limit with
  | none =>
    rw [Replay.challenge_at (pk) k (R.policy (pk)) (reporterAt V q₂ none)
      (reporter (ask) V.hash V.client (enc) (prv) q₂) rfl]
    exact reporter_law (pk) (ask) V.hash k (R.policy (pk)) V.client (enc) (prv) q₂
  | some t =>
    rw [Replay.challenge_at (pk) k (R.policy (pk)) (reporterAt V q₂ (some t))
      (limited (ask) V.hash V.client (enc) (prv) q₂ t) rfl]
    exact limited_law (pk) (ask) V.hash k (R.policy (pk)) V.client (enc) (prv) q₂ t

theorem point [Fintype N] (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s) :
    (Replay.project <$> T =ᵈ baseline R V k) ∧
    (∀ r ∈ support T, Replay.History (pk) k (R.policy (pk)) V.client s r.1.1) ∧
    Pr{let r ← T}[missing (pk) (ask) V.hash k (enc) r] ≤ fee (Fintype.card N) q₁ q₂ limit ∧
    cost q₂ limit (T) := by
  have hp := R.installed k
  cases limit with
  | none =>
    obtain ⟨law,hist,miss,budget⟩ :=
      Replay.online_replay (pk) (ask) V.hash k (R.policy (pk)) V.client (enc) (prv)
        q₂ (h.injective _ hp) q₁ (h.prior _ hp) (h.phase _ hp) s (h.signs _ hp)
    refine ⟨law,fun r hr => (hist r hr).1,?_,budget⟩
    simp only [fee, add_zero]
    exact miss
  | some t =>
    obtain ⟨law,hist,miss,budget⟩ :=
      Replay.online_capped (pk) (ask) V.hash k (R.policy (pk)) V.client (enc) (prv)
        q₂ t (h.injective _ hp) q₁ (h.prior _ hp) (h.phase _ hp) s (h.signs _ hp)
    exact ⟨law,fun r hr => (hist r hr).1,miss,budget⟩

end DeviceBinding.SharpDate.Keyed.Sample

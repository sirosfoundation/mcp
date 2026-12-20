-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpSetupRecovery
import DeviceBinding.SharpReplayNonce
import DeviceBinding.SharpReplayFibre

/-! A concrete nonce codec and reduction allowance. The oracle still
returns independent logical 384-bit words at distinct tagged inputs.
The equation for the fee makes no claim about the provider games. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Sample.Setup
open Honest.Online OracleComp OracleSpec ENNReal

variable {I Msg St : Type} (draw : ProbComp I) (reg : I → Registration Msg)

open Replay (Nonce32 nonce32)

def use32 (V : Strategy Msg St Nonce32) : Strategy Msg St Nonce32 :=
  { V with nonce := fun _ => nonce32 }

variable (V : Strategy Msg St Nonce32) [DecidableEq Address]
    (q₁ q₂ s : ℕ) (limit : Option ℕ)

omit [DecidableEq Address] in
theorem budgets32 (R : Registration Msg)
    (prior : ∀ p, R.Installed p → IsQueryBoundP (V.client p) (· matches .inl (.inr _)) q₁)
    (phase : ∀ p, R.Installed p → ∀ st n,
      IsQueryBoundP (V.prover p st n) (fun u => u.isRight = true) q₂)
    (signs : ∀ p, R.Installed p → IsQueryBoundP (V.client p) (fun u => u.isRight = true) s) :
    Budgets R (use32 V) q₁ q₂ s :=
  ⟨fun _ _ => Replay.nonce_inj,prior,phase,signs⟩

noncomputable def fee32 (q₁ q₂ : ℕ) (limit : Option ℕ) : ℝ≥0∞ :=
  ((q₁ : ℝ≥0∞) / 2^256 +
    (q₂ + 6 : ℝ≥0∞) * (751432222019733946777019515646767042260 / 2^384)) +
    match limit with
    | none => 0
    | some t => ((q₂ : ℝ≥0∞) + 7) / (t + 1)

omit [DecidableEq Address] in
theorem fee32_eq : fee (Fintype.card Nonce32) q₁ q₂ limit = fee32 q₁ q₂ limit := by
  cases limit <;> simp only [fee32,fee,Replay.tail,Nonce32,Fintype.card_fin,
    Replay.factor_loss,Replay.scalar_fee_exact,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,
    Nat.cast_one]

local notation "V₃₂" => use32 V
local notation "T" => trial draw reg V₃₂ q₂ limit
local notation "E" => fee32 q₁ q₂ limit + charge draw reg (reporterAt V₃₂ q₂ limit)

theorem framed32 (h : ∀ i, Budgets (reg i) V₃₂ q₁ q₂ s) :
    Pr{let z ← T}[FrameMiss z.1 V₃₂ z.2] ≤ E ∧
    Pr{let z ← reference draw reg V₃₂}[NoRow z.1 V₃₂ z.2] ≤ E := by
  have a := bad_event draw reg (use32 V) q₂ limit q₁ s h
  have b := no_record draw reg (use32 V) q₂ limit q₁ s h
  rw [allowance,fee32_eq] at a b
  exact ⟨a,b⟩

end Sample.Setup
end DeviceBinding.SharpDate.Keyed

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpKeyedExplains
import DeviceBinding.SharpSampleRecovery

/-! No change in experiment, sampled client, reductions, or cost when
the actual output is also required to explain the presentation through
the scheme-independent frame. Both uncapped and stopped runs. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Sample
open Honest.Online OracleComp OracleSpec ENNReal

variable {Msg St N : Type} (R : Registration Msg) (V : Strategy Msg St N)

def FrameMiss (r : Trial Msg N) : Prop :=
  let p := R.parameters r.1.1
  let n := V.nonce p r.1.2.2.1
  let d := V.request p
  let saved := r.1.2.2.2
  Replay.Accepted p d n V.hash r.1.1 saved.1 ∧
  ¬ Framed p d n V.hash r.1.1 (R.policy p) r.1.2.1 saved

theorem same_miss (r : Trial Msg N) : FrameMiss R V r ↔ Miss R V r :=
  and_congr_right (fun accepted => not_congr (framed_iff _ _ _ _ _ _ _ _ accepted))

variable [DecidableEq Address] [SampleableType N] [Fintype N]
    (q₂ : ℕ) (limit : Option ℕ)
local notation "T" => play R V q₂ limit
local notation "A" => reporterAt V q₂ limit

theorem frame_recovery (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s) :
    (forget <$> T =ᵈ original R V) ∧
    (∀ r ∈ support T, History R V s r) ∧
    Pr{let r ← T}[FrameMiss R V r] ≤ budget R V q₂ limit q₁ ∧
    Pr{let z ← original R V}[NoRow R V z] ≤ budget R V q₂ limit q₁ ∧
    Runs q₂ limit (T) ∧
    (∀ p, R.Installed p → ∀ {U : Type} (f : Option Report → U),
      IsQueryBoundP (projectClient A f p) (fun u => u.isRight = true) s) := by
  rw [prEvent_congr _ _ _ (same_miss R V)]
  exact recovery R V q₂ limit q₁ s h

end Sample
end DeviceBinding.SharpDate.Keyed

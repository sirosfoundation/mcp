-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpEligibilityExcluded
import DeviceBinding.SharpVecScores

/-! These are probabilities of joint events in the original sampled-key
experiment. The adversary can affect the log, so the bound does not
condition on the log being empty or consisting of ineligible records. -/

namespace DeviceBinding.SharpVec.Honest.Example.Ranges
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online Keyed Keyed.Sample OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {St Nonce : Type} (b : SharpDate.Fixture.Basis) (q : Bool)
    (V : Strategy 5 2 2 BLSScalar St Nonce)
local notation "R" => profile b q
local notation "Z" => Sample.View 5 2 2 BLSScalar Nonce

def AcceptedOriginal (z : Z) : Prop :=
  let p := (R).parameters z.1
  Replay.Accepted p (V.nonce p z.2.2.1) V.hash z.1 z.2.2.2

theorem unsupported_of_no_eligible (z : Z) (ok : AcceptedOriginal b q V z)
    (absent : NoEligible q z.2.1) : NoRow R V z :=
  ⟨ok,no_support b q z.1 z.2.1 absent z.2.2.2.1⟩

variable [DecidableEq (Address 5 2 2)] [SampleableType Nonce] [Fintype Nonce]
    (q₁ q₂ s : ℕ) (limit : Option ℕ)
local notation "O" => original R V
local notation "T" => play R V q₂ limit
local notation "C" => Sample.client V q₂ limit

/-- Each of the four provider events keeps its own actual signing
client. The replay price includes the single cutoff charge if used. -/
noncomputable def allowance : ℝ≥0∞ :=
  Replay.price Nonce q₁ q₂ limit +
    (Pr{let z ← (R).sampled (C credentialOut)}[forged ((R).parameters z.1) z.1 z.2] +
      (Pr{let z ← (R).sampled (C keyOut)}[KeyWin ((R).parameters z.1) z.2.1] +
       Pr{let z ← (R).sampled (C zeroOut)}[ZeroWin ((R).parameters z.1) z.2.1]) +
      Pr{let z ← (R).sampled (C relationOut)}[related ((R).parameters z.1) z.2])

theorem no_eligible_bound (h : Budgets R V q₁ q₂ s) :
    Pr{let z ← O}[AcceptedOriginal b q V z ∧ NoEligible q z.2.1] ≤
      allowance b q V q₁ q₂ limit ∧
    (forget <$> T =ᵈ O) ∧ Replay.Costs q₁ q₂ limit T ∧
    (∀ p, (R).Installed p → ∀ {U : Type} (out : Option (Report 5 2) → Option U),
      IsQueryBoundP (C out p) (fun u => u.isRight = true) s) := by
  obtain ⟨law,_,miss,none,cost,calls⟩ := Sample.recovery R V q₂ limit q₁ s h
  refine ⟨?_,law,cost,calls⟩
  rw [four_scores R V q₂ limit] at miss
  refine le_trans (prEvent_mono _ _ _ ?_) (none.trans miss)
  exact fun z hz => unsupported_of_no_eligible b q V z hz.1 hz.2

theorem singleton_bound (h : Budgets R V q₁ q₂ s) (side : Bool) (wrong : q ≠ side) :
    Pr{let z ← O}[AcceptedOriginal b q V z ∧
      ∃ a : Entry 5 BLSScalar, z.2.1 = [a] ∧ a.raw = raw side] ≤
      allowance b q V q₁ q₂ limit := by
  refine le_trans (prEvent_mono _ _ _ ?_) (no_eligible_bound b q V q₁ q₂ s limit h).1
  rintro z ⟨ok,a,log,m⟩
  refine ⟨ok,?_⟩
  rw [log]
  exact singleton q side wrong m

end DeviceBinding.SharpVec.Honest.Example.Ranges

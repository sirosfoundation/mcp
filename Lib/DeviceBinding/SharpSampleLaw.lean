-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSamplePoint

/-! A joint experiment. The sampled key is retained by the challenger to
score the same original, successful pre-nonce ledger and client report.
Only the public registration is passed to the submitting program. -/

namespace DeviceBinding.SharpDate.Keyed.Sample
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest.Online OracleComp OracleSpec ENNReal

variable {Msg St N : Type}
open MeasureTheory Rewinding

abbrev Issuer := BLSScalarˣ
abbrev Trial (Msg N : Type) := (Issuer × Log Msg × N × Replay.Saved) × ℕ
abbrev View (Msg N : Type) := Issuer × Original Msg N
abbrev Answer (Msg : Type) := Issuer × Option Report × Log Msg

def attach (k : Issuer) (r : Run Msg N) : Trial Msg N := ((k,r.1),r.2)
def remove (r : Trial Msg N) : Run Msg N := (r.1.2,r.2)
def forget (r : Trial Msg N) : View Msg N := (r.1.1, Replay.project (remove r))


variable (R : Registration Msg) (V : Strategy Msg St N)
    [DecidableEq Address] [SampleableType N] (q₂ : ℕ) (limit : Option ℕ)

noncomputable def play : ProbComp (Trial Msg N) := do
  let k ← keys
  attach k <$> run R V q₂ limit k

noncomputable def original : ProbComp (View Msg N) := do
  let k ← keys
  Prod.mk k <$> baseline R V k

def send (z : Trial Msg N) : Answer Msg :=
  let p := R.parameters z.1.1
  (z.1.1,returned p (V.request p) V.hash (V.nonce p) (remove z))

theorem send_law : R.sampled (reporterAt V q₂ limit) = send R V <$> play R V q₂ limit := by
  rw [Registration.sampled,play,map_bind]
  refine bind_congr fun k => ?_
  dsimp only
  rw [forward R V q₂ limit k,Functor.map_map,Functor.map_map]
  rfl

def Miss (r : Trial Msg N) : Prop :=
  let p := R.parameters r.1.1
  missed p (V.request p) V.hash r.1.1 (R.policy p) (V.nonce p) (remove r)

def NoRow (z : View Msg N) : Prop :=
  let p := R.parameters z.1
  unsupported p (V.request p) V.hash z.1 (R.policy p) (V.nonce p) z.2

def NoPairs (r : Trial Msg N) : Prop :=
  let p := R.parameters r.1.1
  missing p (V.request p) V.hash r.1.1 (V.nonce p) (remove r)

def History (s : ℕ) (r : Trial Msg N) : Prop :=
  let p := R.parameters r.1.1
  Replay.History p r.1.1 (R.policy p) V.client s r.1.2.1

def Runs (Q : ProbComp (Trial Msg N)) : Prop :=
  match limit with
  | none => expRuns Q ≤ (q₂ : ℝ≥0∞) + 7
  | some t => ∀ z ∈ support Q, z.2 ≤ t+1

variable [Fintype N]
local notation "T" => play R V q₂ limit

variable (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s)
include h

theorem original_law : forget <$> T =ᵈ original R V := by
  rw [play,map_bind,original]
  apply EvalDistEq.bind_right
  intro k
  have law := ((point R V q₂ limit k q₁ s h).1).map (Prod.mk k)
  rw [Functor.map_map] at law ⊢
  exact law

theorem logged : ∀ r ∈ support T, History R V s r := by
  intro r hr
  rw [play,mem_support_bind_iff] at hr
  obtain ⟨k,_,hr⟩ := hr
  rw [support_map] at hr
  obtain ⟨y,hy,rfl⟩ := hr
  exact (point R V q₂ limit k q₁ s h).2.1 y hy

theorem noPairs_bound :
    Pr{let r ← T}[NoPairs R V r] ≤ fee (Fintype.card N) q₁ q₂ limit := by
  rw [play]
  refine prEvent_bind_le_of_forall_le _ _ _ fun k => ?_
  rw [prEvent_map]
  exact (point R V q₂ limit k q₁ s h).2.2.1

theorem runs : Runs q₂ limit (T) := by
  cases limit with
  | none =>
    change expRuns (play R V q₂ none) ≤ (q₂ : ℝ≥0∞) + 7
    let : MeasurableSpace Issuer := ⊤
    rw [expRuns_eq_expectedCalls,play,expectedCalls_bind]
    calc
      _ ≤ ∫⁻ _, ((q₂ : ℝ≥0∞) + 7) ∂𝒟[keys] := by
        apply lintegral_mono
        intro k
        change expectedCalls ((fun z : Run Msg N => ((k,z.1),z.2)) <$> run R V q₂ none k) ≤ _
        rw [expectedCalls_map_output (Prod.mk k),← expRuns_eq_expectedCalls]
        exact (point R V q₂ none k q₁ s h).2.2.2
      _ ≤ _ := by
        rw [lintegral_const]
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one keys)
  | some t =>
    intro r hr
    rw [play,mem_support_bind_iff] at hr
    obtain ⟨k,_,hr⟩ := hr
    rw [support_map] at hr
    obtain ⟨y,hy,rfl⟩ := hr
    have cap : ∀ z ∈ support (run R V q₂ (some t) k), z.2 ≤ t+1 :=
      (point R V q₂ (some t) k q₁ s h).2.2.2
    exact cap y hy

end DeviceBinding.SharpDate.Keyed.Sample

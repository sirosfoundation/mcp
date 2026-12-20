-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestMonitored

/-! Complete replay runs, counted only on actual releases. The holder
uses no replay runs for either stop. This is a count of complete runs;
it does not measure work for signing, sampling the tape or local checks. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory

variable {A B : Type}

noncomputable def completeRuns (X : ProbComp A) (count : A → ℕ) : ℝ≥0∞ :=
  expRuns ((fun z => ((),count z)) <$> X)

theorem completeRuns_map (X : ProbComp A) (f : A → B) (count : B → ℕ) :
    completeRuns (f <$> X) count = completeRuns X (fun a => count (f a)) := by
  rw [completeRuns,Functor.map_map]
  rfl

theorem completeRuns_stop (z : A) (count : A → ℕ) (stop : count z = 0) :
    completeRuns (pure z) count = 0 := by
  rw [completeRuns,map_pure,expRuns_eq_expectedCalls,stop]
  simp

theorem completeRuns_bind (X : ProbComp A) (f : A → ProbComp B)
    (count : B → ℕ) (release : B → Prop) (limit : ℝ≥0∞)
    (bound : ∀ a, completeRuns (f a) count ≤ limit * Pr{let z ← f a}[release z]) :
    completeRuns (X >>= f) count ≤ limit * Pr{let z ← X >>= f}[release z] := by
  let : MeasurableSpace A := ⊤
  rw [completeRuns,map_bind,expRuns_eq_expectedCalls,expectedCalls_bind,
    prEvent_bind_eq_lintegral_of_discrete,← lintegral_const_mul _ Measurable.of_discrete]
  apply lintegral_mono
  intro a
  have ha := bound a
  rw [completeRuns,expRuns_eq_expectedCalls] at ha
  exact ha

theorem completeRuns_average (X : ProbComp A) (f : A → ProbComp B)
    (count : B → ℕ) (limit : ℝ≥0∞)
    (bound : ∀ a, completeRuns (f a) count ≤ limit) :
    completeRuns (X >>= f) count ≤ limit := by
  let : MeasurableSpace A := ⊤
  rw [completeRuns,map_bind,expRuns_eq_expectedCalls,expectedCalls_bind]
  refine (lintegral_mono (g := fun _ => limit) ?_).trans (by simp)
  intro a
  have ha := bound a
  rw [completeRuns,expRuns_eq_expectedCalls] at ha
  exact ha

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) [DecidableEq Address] (start : Table)

theorem capture_cost (w : Credential) (n : PluginNonce) (r : Draw d) :
    let C := capture p d n hash cyclic w r start
    completeRuns C (fun z => z.2.2) ≤ 10 * Pr{let z ← C}[z.2.1 ≠ none] := by
  dsimp only [capture]
  split
  · let P := Replay.threeCalls p d n hash cyclic w r
    have budget := Replay.cost p d n hash start P 3
    norm_num at budget
    rw [completeRuns_map,completeRuns,expRuns_eq_expectedCalls]
    have same := expectedCalls_map_output (fun _ => ()) (Replay.trial p d n hash start P 3)
    refine same.le.trans ?_
    rw [← expRuns_eq_expectedCalls,prEvent_map]
    simpa [save] using budget
  · rw [completeRuns_stop (A := Captured) ((none,start),none,0) (fun z => z.2.2) rfl]
    exact zero_le

local notation "S" => scored p d hash cyclic x policy m pk h nonce start

theorem scored_cost :
    completeRuns S (fun z => z.1.2.2) ≤ 10 * Pr{let z ← S}[z.1.2.1 ≠ none] := by
  unfold scored
  apply completeRuns_bind (X := ($ᵗ BLSScalar)) (B := Scored Raw d)
  intro e
  cases issue p x policy m pk e with
  | none =>
    rw [completeRuns_stop (A := Scored Raw d) ((stopped start,none,0),none) (fun z => z.1.2.2) rfl]
    exact zero_le
  | some a =>
    apply completeRuns_bind (X := nonce) (B := Scored Raw d)
    intro n
    apply completeRuns_bind (X := (draws d)) (B := Scored Raw d)
    intro r
    rw [completeRuns_map,prEvent_map]
    exact capture_cost p d hash cyclic start (credential h a.input a.reply) n r


end DeviceBinding.SharpDate.Honest

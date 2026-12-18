-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestWarmSample

/-! The budgeted strategy starts with the same warm signing prefix for
every cutoff, also for an uncapped replay. The full support theorem
charges the attempt on the empty-log branch as well. -/

namespace DeviceBinding.SharpDate.Honest.Online.Warm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32)
    (t : Tape Fixture.request) (fallback : Packet) [DecidableEq Address] (limit : Option ℕ)
local notation "A" => Privacy.Row.cell b hash m
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request
local notation "C" => ask b hash m
local notation "V" => strategy b hash m t fallback
local notation "Z" => Registration.beginRun (R) C
local notation "G" => Keyed.Sample.play (R) V 3 limit

theorem play_law : G = (do
    let (k,st,prior,log) ← Z
    let p := (R).parameters k
    let n ← $ᵗ Replay.Nonce32
    let P := Branch.prover b hash t fallback p st n
    let next := match limit with
      | none => Replay.trial p D (Replay.nonce32 n) hash prior P 3
      | some cap => Replay.cappedTrial p D (Replay.nonce32 n) hash prior P 3 cap
    (fun z => ((k,log,n,z.1),z.2)) <$> next) := by
  cases limit <;> simp only [Keyed.Sample.play,Keyed.Sample.run,Replay.cappedPrefix,
    Replay.prefixTrial,Registration.beginRun,map_bind,Functor.map_map,
    bind_assoc,bind_map_left] <;> rfl

omit [DecidableEq Address] in
private theorem ignore_event {X Y : Type} (P : ProbComp X) (f : X → ProbComp Y)
    (test : Y → Prop) (side : X → Prop)
    (equal : ∀ x ∈ support P, ∀ y ∈ support (f x), test y ↔ side x) :
    Pr{let z ← P >>= f}[test z] = Pr{let x ← P}[side x] := by
  classical
  rw [prEvent_bind_eq_tsum,prEvent_eq_tsum_ite P]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ support P
  · by_cases h : side x
    · have yes := prEvent_eq_one_of_forall_mem_support (f x) test
        (fun y hy => (equal x hx y hy).mpr h)
      rw [yes,mul_one,ite_eq_left h]
    · have no := (prEvent_eq_zero_iff (f x) test).mpr
        (fun y hy e => h ((equal x hx y hy).mp e))
      rw [no,mul_zero,ite_eq_right h]
  · have zero : Pr{let a ← P}[a = x] = 0 := by
      exact (prEvent_eq_zero_iff _ _).mpr (fun y hy eq => hx (eq ▸ hy))
    simp [zero]

theorem refusal :
    Pr{let z ← G}[z.1.2.1 = []] = fee := by
  rw [play_law,← sampled_refusal b hash m]
  apply ignore_event
  intro z hz y hy
  obtain ⟨_,_,_,_,_,_,no,_⟩ := sampled_support b hash m hz
  rcases z with ⟨k,st,prior,log⟩
  simp only [mem_support_bind_iff,support_map] at hy
  obtain ⟨_,_,_,_,rfl⟩ := hy
  exact no.symm

theorem history {r} (mem : r ∈ support G) :
    let k := r.1.1
    let p := (R).parameters k
    let l := (R).policy p
    ∃ word e,
      ((issue p k l 1 b.g e).map Entry.reply,Privacy.Row.initial b hash m word,
        [((b.g,1),e)]) ∈ support (attempts p k l C) ∧
      r.1.2.1 = (issue p k l 1 b.g e).toList := by
  have hist := Keyed.Sample.logged (R) V 3 limit 1 1 (budgets b hash m t fallback) r mem
  obtain ⟨st,prior,calls,run,_,log⟩ := hist.2.2
  obtain ⟨_,_,_,word,e,hc,hp,_,hr,hs⟩ := attempted b hash m _ _ _ run
  dsimp only at hc hp hr hs
  refine ⟨word,e,?_,log.trans hs⟩
  rw [← hc,← hp,← hr]
  exact run

end DeviceBinding.SharpDate.Honest.Online.Warm

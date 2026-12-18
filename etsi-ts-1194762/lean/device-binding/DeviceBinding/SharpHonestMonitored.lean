-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCapture
import DeviceBinding.SharpHonestExact

/-! Replay for the single raw signing trial, with the original retained
on every branch. The extra draw in 'scored' is only for comparing
the recovered witness with the exact signing and wallet data. It is
erased by 'monitored' and is not supplied to a public reader. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

abbrev Monitored (Raw : Type) := Trial Raw × Option Replay.Saved × ℕ
abbrev Scored (Raw : Type) (d : Request) := Monitored Raw × Option (Draw d)

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)

def annotate (a : Entry Raw) (n : PluginNonce) (r : Draw d)
    (u : Captured) : Scored Raw d :=
  ((recorded a n u.1,u.2),some r)

def readRecorded (z : Trial Raw) : Option Replay.Decor :=
  z.nonce.bind fun n => retain p d n hash z.result

variable [DecidableEq Address]

noncomputable def scored : ProbComp (Scored Raw d) := do
  let e ← $ᵗ BLSScalar
  match issue p x policy m pk e with
  | none => pure ((stopped start,none,0),none)
  | some a => do
    let n ← nonce
    let r ← draws d
    annotate d a n r <$> capture p d n hash cyclic (credential h a.input a.reply) r start

local notation "S" => scored p d hash cyclic x policy m pk h nonce start

noncomputable def monitored : ProbComp (Monitored Raw) :=
  Prod.fst <$> S

local notation "M" => monitored p d hash cyclic x policy m pk h nonce start
local notation "H" => trial p d hash cyclic x policy m pk h nonce start
local notation "I" => issue p x policy m pk

theorem scored_original : (fun z => z.1.1) <$> S =ᵈ H := by
  rw [scored,trial,map_bind]
  refine EvalDistEq.bind EvalDistEq.rfl fun e => ?_
  cases hs : I e with
  | none => simp
  | some a =>
    simp only [afterIssue,threeRead,map_bind,Functor.map_map]
    refine EvalDistEq.bind EvalDistEq.rfl fun n => ?_
    refine EvalDistEq.bind EvalDistEq.rfl fun r => ?_
    have law := (capture_original p d n hash cyclic (credential h a.input a.reply)
      r start).map (recorded a n)
    rw [Functor.map_map] at law
    exact law

theorem monitored_original : Prod.fst <$> M =ᵈ H := by
  rw [monitored,Functor.map_map]
  exact scored_original p d hash cyclic x policy m pk h nonce start

theorem scored_support {z : Scored Raw d} (hz : z ∈ support S) :
    ∃ e, (I e = none ∧ z = ((stopped start,none,0),none)) ∨
      ∃ a n r u, I e = some a ∧ n ∈ support nonce ∧ r ∈ support (draws d) ∧
        u ∈ support (capture p d n hash cyclic (credential h a.input a.reply) r start) ∧
        z = annotate d a n r u := by
  rw [scored,mem_support_bind_iff] at hz
  obtain ⟨e,_,step⟩ := hz
  refine ⟨e,?_⟩
  cases hs : I e with
  | none =>
    simp only [hs,support_pure,Set.mem_singleton_iff] at step
    exact .inl ⟨rfl,step⟩
  | some a =>
    simp only [hs,mem_support_bind_iff,support_map] at step
    obtain ⟨n,hn,r,hr,u,hu,rfl⟩ := step
    exact .inr ⟨a,n,r,u,rfl,hn,hr,hu,rfl⟩

/-- All releases retain the actual three replies read back from the
post-attempt cache. On both kinds of stop the cache is the prior cache
and the replay run count is zero. -/
theorem monitored_reads {z : Monitored Raw} (hz : z ∈ support M) :
    readRecorded p d hash z.1 = z.2.1.map Prod.fst ∧
    (z.2.1 = none ↔ z.1.result.1 = none) ∧
    (z.2.1 = none → z.1.result.2 = start ∧ z.2.2 = 0) := by
  rw [monitored,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  obtain ⟨e,⟨_,rfl⟩ | ⟨a,n,r,u,_,_,_,hu,rfl⟩⟩ :=
    scored_support p d hash cyclic x policy m pk h nonce start hy
  · exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
  · exact capture_reads p d n hash cyclic (credential h a.input a.reply) r start hu

theorem scored_success (v : BLSScalar) (setup : Setup p x)
    (ok : Admissible p d policy m pk h v) :
    Pr{let z ← S}[Success p d hash x policy m pk z.1.1] = (1 - fee) ^ 3 := by
  have law := scored_original p d hash cyclic x policy m pk h nonce start
  have same := law.prEvent_eq (Success p d hash x policy m pk)
  rw [prEvent_map] at same
  exact same.trans (success_exact p d hash cyclic x start policy m pk h v nonce setup ok)


end DeviceBinding.SharpDate.Honest

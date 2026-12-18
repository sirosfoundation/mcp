-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeClipping
import DeviceBinding.SharpBridgeTrial

/-! The operational cutoff clips just the run counter of the installed
one-request wallet. The prefix retains the actual earlier lookups, signing
reply and ledger. Refusal and both pre-read tests remain in the law. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
open Honest Honest.Online Privacy.Sampled Keyed

variable {Raw : Type}

def trimCharge (t : ℕ) (z : ScoredTrace Raw) : ScoredTrace Raw :=
  (z.1,z.2.1,z.2.2.1,min z.2.2.2 (t+1))

variable (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) [DecidableEq Address]

local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3
local notation "Simple" => Sample.Setup.trial Draw Regs V 3

variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
    (t : ℕ) (ht : 3 ≤ t)
include ok ht

private theorem phase_limit (k : BLSScalarˣ) (words : List FieldWord)
    (prior : Honest.Table) (e : BLSScalar) (n : Replay.Nonce32) :
    let p := R.parameters k
    let a := issue p k (R.policy p) (i.raw p) (i.point p) e
    let P := prover R r i dummy p (words,a.map Entry.reply) n
    Replay.cappedTrial p (r.range p) (Replay.nonce32 n) r.hash prior P 3 t =ᵈ
      (fun z : Replay.Saved × ℕ => (z.1, min z.2 (t+1))) <$>
        Replay.trial p (r.range p) (Replay.nonce32 n) r.hash prior P 3 := by
  let p := R.parameters k
  dsimp only
  cases hs : issue (R.parameters k) k (R.policy p) (i.raw p) (i.point p) e with
  | none => exact stop_clipped p (r.range p) (Replay.nonce32 n) r.hash prior dummy 3 t
  | some a =>
    obtain ⟨v,hv⟩ := ok () p (R.installed k)
    obtain ⟨eq,ready⟩ := ready_of_issue p (r.range p) k (R.policy p) (i.raw p) (i.point p)
      (i.holder p) v (R.setup k) hv e hs
    have req : Honest.request (R.policy p) (i.raw p) (i.point p) = some a.input := by
      rw [eq]
      exact request_eq p (r.range p) k (R.policy p) (i.raw p) (i.point p)
        (i.holder p) v (R.setup k) hv
    have actual : prover R r i dummy p (words,some a.reply) n =
        random p (r.range p) (Replay.nonce32 n) r.hash R.cyclic
          (credential (i.holder p) a.input a.reply) dummy := by
      unfold prover
      dsimp only
      erw [req]
      rfl
    simp only [Option.map_some]
    rw [actual]
    exact random_clipped_at p (r.range p) (Replay.nonce32 n) r.hash prior R.cyclic
      _ dummy k ready t ht

theorem trials_clipped :
    Whole (some t) =ᵈ trimCharge t <$> Whole none := by
  simp only [Sample.Recorded.trials,Sample.Setup.joint,Sample.Recorded.full,
    pure_bind,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  intro k
  let p := R.parameters k
  have pre := ReadList.start_law path (Profile.Lookups.request i) p (k : BLSScalar) (R.policy p)
  change start p k (R.policy p) (V).client = _ at pre
  rw [Sample.Recorded.playAt,Sample.Recorded.playAt,pre]
  simp only [bind_assoc,pure_bind,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  rintro ⟨ws,prior⟩
  apply EvalDistEq.bind_right
  intro e
  apply EvalDistEq.bind_right
  intro n
  let a := issue p k (R.policy p) (i.raw p) (i.point p) e
  let add (z : Replay.Saved × ℕ) : ScoredTrace Raw :=
    (R,((ws,a.map Entry.reply),prior),(k,a.toList,n,z.1),z.2)
  have law := (phase_limit R r i dummy ok t ht k ws prior e n).map add
  rw [Functor.map_map] at law
  exact law

theorem frame_clipped :
    Pr{let z ← Simple (some t)}[Sample.FrameMiss z.1 V z.2] =
      Pr{let z ← Simple none}[Sample.FrameMiss z.1 V z.2] := by
  rw [← (Sample.Recorded.trial_law Draw Regs V 3 (some t)).prEvent_eq,prEvent_map,
      ← (Sample.Recorded.trial_law Draw Regs V 3 none).prEvent_eq,prEvent_map,
      (trials_clipped R r i dummy path ok t ht).prEvent_eq,prEvent_map]
  rfl

end DeviceBinding.SharpDate.Bridge

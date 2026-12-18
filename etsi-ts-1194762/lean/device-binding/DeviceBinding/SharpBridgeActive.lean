-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeMonitor
import DeviceBinding.SharpBridgeReplay
import DeviceBinding.SharpBridgeSigning

/-! One draw before all challenge-indexed actions, then the actual three
queries and their replay siblings. This calculation includes refusals
and requires no conditioning on acceptance or the prior addresses. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt)

variable [DecidableEq Address] (k : BLSScalarˣ)
    (words : List FieldWord) (prior : Honest.Table)
local notation "p" => R.parameters k
local notation "d" => r.range (p)
local notation "l" => R.policy (p)
local notation "m" => i.raw (p)
local notation "pk" => i.point (p)
local notation "h" => i.holder (p)
local notation "N" => (Replay.nonce32 <$> ($ᵗ Replay.Nonce32))
local notation "C" => capAnswer (p) (l) (d) r.hash R.cyclic (m) (pk) (h) N prior
local notation "U" => (fun t : ReplayOutput × Log Raw => ((words,prior),R,k,t))

noncomputable def playPost (a : Option (Entry Raw)) : ProbComp (ScoredTrace Raw) := do
  let tag ← $ᵗ Replay.Nonce32
  let st := (words,a.map Entry.reply)
  (fun z => (R,(st,prior),((k,a.toList,tag,z.1),z.2))) <$>
    Replay.cappedTrial (p) (d) (Replay.nonce32 tag) r.hash prior
      (prover R r i dummy (p) st tag) 3 3

theorem play_coin (e : BLSScalar) :
    let a := issue (p) k (l) (m) (pk) e
    monitor r <$> playPost R r i dummy k words prior a =ᵈ
      (fun z => U (z,a.toList)) <$> C (a.map Entry.reply) (fun _ => none) := by
  dsimp only
  cases hs : issue (p) k (l) (m) (pk) e with
  | none =>
    simp only [playPost,map_bind,Functor.map_map,Option.map_none,Option.toList_none,
      capAnswer,map_pure]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Replay.Nonce32) _)
    apply EvalDistEq.bind_right
    intro tag
    exact EvalDistEq.map_const
      (Replay.cappedTrial (p) (d) (Replay.nonce32 tag) r.hash prior
        (prover R r i dummy (p) (words,none) tag) 3 3)
      (U ((none,(none,prior),none,0),[]))
  | some a =>
    have log := (exact_entry (p) k (l) (m) (pk) e hs).2
    have req : Honest.request (l) (m) (pk) = some a.input :=
      (request_iff (l) (m) (pk) a.input).mpr
        ⟨log.2.2.2.1,log.2.2.2.2.1,log.2.2.2.2.2.1,log.2.2.2.2.2.2.1⟩
    simp only [playPost,map_bind,Functor.map_map,capAnswer,req,bind_map_left,
      Option.map_some,Option.toList_some]
    apply EvalDistEq.bind_right
    intro tag
    let w := Honest.credential (h) a.input a.reply
    have eq : prover R r i dummy (p) (words,some a.reply) tag =
        random (p) (d) (Replay.nonce32 tag) r.hash R.cyclic w dummy := by
      unfold prover
      dsimp only
      erw [req]
      rfl
    rw [eq]
    have v := (random_cap_capture (p) (d) (Replay.nonce32 tag) r.hash R.cyclic
      w dummy prior (random_replay (p) (d) (Replay.nonce32 tag) r.hash prior R.cyclic w dummy)).map
        (fun out => U ((some (Replay.nonce32 tag),out),[a]))
    rw [Functor.map_map,map_bind] at v
    exact v

theorem play_key :
    let P := plan (Profile.Prefix.scope r prior) i
    monitor r <$> (do
      let e ← $ᵗ BLSScalar
      playPost R r i dummy k words prior (issue (p) k (l) (m) (pk) e)) =ᵈ
        U <$> challenge (p) k (l) (R.cappedHolder P) := by
  dsimp only
  rw [capped_signing,map_bind,map_bind]
  apply EvalDistEq.bind_right
  intro e
  rw [Functor.map_map]
  exact play_coin R r i dummy k words prior e

end DeviceBinding.SharpDate.Bridge

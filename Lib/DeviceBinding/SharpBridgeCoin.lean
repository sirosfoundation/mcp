-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeProgram
import DeviceBinding.SharpBridgeFixed

/-! Expand the stopped experiment at the actual response of the issuer.
The draw of a nonce is erased on a refusal only. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable (params : Parameters) (range : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • params.pg.Y1))
    (w : Credential) (fallback : Packet)

theorem random_original [DecidableEq Address] (start : Honest.Table) :
    decode params range n hash start <$>
      Replay.original params range n hash start (random params range n hash cyclic w fallback) =ᵈ
      Honest.threeRead params range n hash cyclic w start := by
  rw [random, sample_original, map_bind, Honest.threeRead]
  apply EvalDistEq.bind_right
  exact fixed_original params range n hash cyclic w fallback start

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
local notation "T" => Honest.trial (p) (d) r.hash R.cyclic k (l) (m) (pk) (h) N prior
local notation "U" => (fun t : Honest.Trial Raw => ((words,prior),R,k,t))

noncomputable def post (a : Option (Entry Raw)) : ProbComp (InputTrace Raw) := do
  let tag ← $ᵗ Replay.Nonce32
  let st := (words,a.map Entry.reply)
  (fun o => (R,(st,prior),k,a.toList,tag,o)) <$>
    Replay.original (p) (d) (Replay.nonce32 tag) r.hash prior (prover R r i dummy (p) st tag)

theorem coin (e : BLSScalar) :
    let a := issue (p) k (l) (m) (pk) e
    inspect r <$> post R r i dummy k words prior a =ᵈ U <$> (match a with
      | none => pure (Honest.stopped prior)
      | some entry => afterIssue (p) (d) r.hash R.cyclic (h) N prior entry) := by
  dsimp only
  cases hs : issue (p) k (l) (m) (pk) e with
  | none =>
    simp only [post,map_bind,Functor.map_map,Option.map_none,Option.toList_none,map_pure]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Replay.Nonce32) _)
    apply EvalDistEq.bind_right
    intro tag
    exact EvalDistEq.map_const
      (Replay.original (p) (d) (Replay.nonce32 tag) r.hash prior
        (prover R r i dummy (p) (words,none) tag))
      (U (Honest.stopped prior))
  | some a =>
    have log := (exact_entry (p) k (l) (m) (pk) e hs).2
    have req : Honest.request (l) (m) (pk) = some a.input :=
      (request_iff (l) (m) (pk) a.input).mpr
        ⟨log.2.2.2.1,log.2.2.2.2.1,log.2.2.2.2.2.1,log.2.2.2.2.2.2.1⟩
    simp only [post,map_bind,Functor.map_map,afterIssue,bind_map_left,
      Option.map_some,Option.toList_some]
    apply EvalDistEq.bind_right
    intro tag
    have eq : prover R r i dummy (p) (words,some a.reply) tag =
        random (p) (d) (Replay.nonce32 tag) r.hash R.cyclic
          (Honest.credential (h) a.input a.reply) dummy := by
      unfold prover
      dsimp only
      erw [req]
      rfl
    rw [eq]
    have v := (random_original (p) (d) (Replay.nonce32 tag) r.hash R.cyclic
      (Honest.credential (h) a.input a.reply) dummy prior).map
        (fun out => U (Honest.recorded a (Replay.nonce32 tag) out))
    rw [Functor.map_map] at v
    exact v

end DeviceBinding.SharpDate.Bridge

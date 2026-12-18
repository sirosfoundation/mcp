-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestStrategy
import DeviceBinding.SharpReplayReachable
import DeviceBinding.SharpKeyedExplains
import DeviceBinding.SharpKeyedExactBound

/-! A positive-mass branch of the sampled one-signing-call strategy.
The original packet and the public replay use the same singleton
signing log. This is a functional check for a fixed wallet tape. The
deliberately related generators supply no security premise. -/

namespace DeviceBinding.SharpDate.Honest.Online.Branch
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest)
    (t : Tape Fixture.request) (fallback : Packet)
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request


local notation "V" => strategy b hash t fallback
variable (k : BLSScalarˣ) (e : BLSScalar) (n : Replay.Nonce32) [DecidableEq Address]
local notation "P" => Registration.parameters (R) k
local notation "L" => Registration.policy (R) (P)
local notation "Q" => Replay.nonce32 n
local notation "Orig" => Keyed.Sample.original (R) (V)
local notation "Game" => Keyed.Sample.play (R) (V) 3 none

structure Reached (a : Entry ℕ) (z : Replay.Decor) (s : Replay.Siblings) : Prop where
  reply : issue (P) k (L) 1 b.g e = some a
  raw : a.raw = 1
  input : a.input = (b.g,1)
  coin : a.reply.2 = e
  log : Logged (P) k (L) 1 b.g a
  original : (k,[a],n,z) ∈ support Orig
  replay : ((k,[a],n,z,some s),4) ∈ support Game
  accepted : Replay.Accepted (P) D Q hash k z
  native : Replay.Native (P) D Q hash z.1 s
  report : Keyed.submit (P) D Q hash (z,some s) = some (.credential (wallet b a.reply) 1)
  valid : Keyed.Valid (P) D Q hash z.1 s k (wallet b a.reply) 1
  selected : Keyed.Record (P) k (L) [a] (wallet b a.reply) a
  delivered : Keyed.ExactDelivery (P) D Q hash (wallet b a.reply) (draw t) k (L) [a] (z,some s)
  framed : Keyed.Framed (P) D Q hash k (L) [a] (z,some s)

theorem reached_from {a : Entry ℕ} (hit : issue (P) k (L) 1 b.g e = some a) :
    ∃ z s, Reached b hash t fallback k e n a z s := by
  obtain ⟨raw,inp,coin,log,ok⟩ := ready b k e t hit
  have all := start_logged (P) k (L) (ask b) (supported b k e hit)
  have mem : Keyed.subject (P) (wallet b a.reply) ∈ inputs [a] := by
    refine List.mem_map.mpr ⟨a,by simp,inp.trans ?_⟩
    exact Prod.ext (one_smul (BLSScalar) b.g).symm rfl
  obtain ⟨z,s,trialMem,orig,acc,pairs⟩ :=
    Replay.joint_reached (P) D Q hash (R).cyclic (wallet b a.reply) (draw t) k ok
  have delivery := (Keyed.exact_iff (P) D Q hash (R).cyclic (wallet b a.reply)
    (draw t) k (L) [a] ok all mem trialMem).mpr ⟨s,rfl,pairs⟩
  have frame := Keyed.delivered_frame (P) D Q hash k (L) [a] _ acc delivery.1
  obtain ⟨_,valid⟩ := Keyed.honest_valid (P) D Q hash (R).cyclic
    (wallet b a.reply) (draw t) k _ ok trialMem rfl
  have found : Keyed.selectRow (P) [a] (wallet b a.reply) ≠ none :=
    fun h => (Keyed.absent _ _ _).mp h mem
  obtain ⟨c,scan⟩ := Option.ne_none_iff_exists'.mp found
  have row := Keyed.selectRow_sound (P) k (L) [a] all (wallet b a.reply) scan
  have same := List.mem_singleton.mp row.member
  subst c
  exact ⟨z,s,hit,raw,inp,coin,log,original_support b hash t fallback k e n hit z orig,
    play_support b hash t fallback k e n hit (z,some s) 4 trialMem,acc,pairs,
    delivery.2,valid,row,delivery,frame⟩

theorem reachable (nz : (k : BLSScalar) + e ≠ 0) :
    ∃ a z s, Reached b hash t fallback k e n a z s := by
  obtain ⟨a,hit⟩ := issuing b k e nz
  exact ⟨a,reached_from b hash t fallback k e n hit⟩

theorem positive (nz : (k : BLSScalar) + e ≠ 0) :
    0 < Pr{let r ← Game}[∃ a z s, r = ((k,[a],n,z,some s),4) ∧
      Reached b hash t fallback k e n a z s] := by
  obtain ⟨a,z,s,h⟩ := reachable b hash t fallback k e n nz
  exact (prEvent_pos_iff _ _).mpr ⟨_,h.replay,a,z,s,rfl,h⟩

theorem fixture :
    ∃ a z s, Reached b hash t fallback 1 1 n a z s ∧ wallet b a.reply = Fixture.tag b := by
  obtain ⟨a,hit,w⟩ := (fixture_calls b).1
  obtain ⟨params,policy⟩ := Privacy.PairTest.unchanged_at_one b
  have same : issue ((R).parameters 1) 1 ((R).policy ((R).parameters 1)) 1 b.g 1 = some a := by
    rw [policy,params]
    exact hit
  obtain ⟨z,s,h⟩ := reached_from b hash t fallback 1 1 n same
  rw [h.input] at w
  exact ⟨a,z,s,h,w⟩

end DeviceBinding.SharpDate.Honest.Online.Branch

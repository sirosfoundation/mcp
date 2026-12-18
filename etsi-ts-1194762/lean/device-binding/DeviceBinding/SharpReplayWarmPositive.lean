-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayWarmSupport

/-! A supported success of the single-call public warm strategy.
The first DATE read is fixed before issuer and nonce sampling. A
distinct supported nonce yields a possible four-run return, including
the original authentication and the issued row chosen by the scanner. -/

namespace DeviceBinding.SharpDate.Honest.Online.Warm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32)
    (t : Tape Fixture.request) (fallback : Packet)
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request
local notation "V" => strategy b hash m t fallback
variable (k : BLSScalarˣ) (e : BLSScalar) (n : Replay.Nonce32) [DecidableEq Address]
local notation "P" => Registration.parameters (R) k
local notation "L" => Registration.policy (R) (P)
local notation "Q" => Replay.nonce32 n
local notation "Orig" => Keyed.Sample.original (R) (V)
local notation "Game" => Keyed.Sample.play (R) (V) 3 none
variable (word : FieldWord)
local notation "T" => Privacy.Row.initial b hash m word
local notation "C" => ask b hash m

open Branch (draw)

structure Reached (a : Entry ℕ) (z : Replay.Decor) (s : Replay.Siblings) : Prop where
  reply : issue (P) k (L) 1 b.g e = some a
  raw : a.raw = 1
  input : a.input = (b.g,1)
  coin : a.reply.2 = e
  log : Logged (P) k (L) 1 b.g a
  prefix_mem : (some a.reply,T,[a]) ∈ support (start (P) k (L) C)
  trial_mem : ((z,some s),4) ∈ support (Replay.trial (P) D Q hash T
    (Replay.threeCalls (P) D Q hash (R).cyclic (Branch.wallet b a.reply) (draw t)) 3)
  original : (k,[a],n,z) ∈ support Orig
  replay : ((k,[a],n,z,some s),4) ∈ support Game
  accepted : Replay.Accepted (P) D Q hash k z
  native : Replay.Native (P) D Q hash z.1 s
  report : Keyed.submit (P) D Q hash (z,some s) = some (.credential (Branch.wallet b a.reply) 1)
  valid : Keyed.Valid (P) D Q hash z.1 s k (Branch.wallet b a.reply) 1
  selected : Keyed.Record (P) k (L) [a] (Branch.wallet b a.reply) a
  delivered : Keyed.ExactDelivery (P) D Q hash (Branch.wallet b a.reply) (draw t) k (L) [a] (z,some s)
  framed : Keyed.Framed (P) D Q hash k (L) [a] (z,some s)

theorem reached_from {a : Entry ℕ} (hit : issue (P) k (L) 1 b.g e = some a) (ne : n ≠ m) :
    ∃ z s, Reached b hash m t fallback k e n word a z s := by
  obtain ⟨raw,inp,coin,log,ok⟩ := Branch.ready b k e t hit
  have pre := supported b hash m k e word hit
  have all := start_logged (P) k (L) C pre
  have mem : Keyed.subject (P) (Branch.wallet b a.reply) ∈ inputs [a] := by
    refine List.mem_map.mpr ⟨a,by simp,inp.trans ?_⟩
    exact Prod.ext (one_smul (BLSScalar) b.g).symm rfl
  obtain ⟨z,s,trialMem,_,acc,pairs⟩ :=
    Replay.joint_reached (P) D Q hash (R).cyclic (Branch.wallet b a.reply) (draw t) k ok
  have same := trial_fresh (P) D Q hash (R).cyclic (Branch.wallet b a.reply) (draw t) T
    (clear b hash m t k n word ne _)
  have warmed := trialMem
  rw [← same] at warmed
  obtain ⟨orig,play⟩ := reached_both b hash m t fallback k e n word hit (z,some s) 4 warmed
  have delivery := (Keyed.exact_iff (P) D Q hash (R).cyclic (Branch.wallet b a.reply)
    (draw t) k (L) [a] ok all mem trialMem).mpr ⟨s,rfl,pairs⟩
  have frame := Keyed.delivered_frame (P) D Q hash k (L) [a] _ acc delivery.1
  obtain ⟨_,valid⟩ := Keyed.honest_valid (P) D Q hash (R).cyclic
    (Branch.wallet b a.reply) (draw t) k T ok warmed rfl
  have found : Keyed.selectRow (P) [a] (Branch.wallet b a.reply) ≠ none :=
    fun h => (Keyed.absent _ _ _).mp h mem
  obtain ⟨c,scan⟩ := Option.ne_none_iff_exists'.mp found
  have row := Keyed.selectRow_sound (P) k (L) [a] all (Branch.wallet b a.reply) scan
  have sameRow := List.mem_singleton.mp row.member
  subst c
  exact ⟨z,s,hit,raw,inp,coin,log,pre,warmed,orig,play,acc,pairs,
    delivery.2,valid,row,delivery,frame⟩

theorem positive (nz : (k : BLSScalar) + e ≠ 0) (ne : n ≠ m) :
    0 < Pr{let r ← Game}[∃ a z s, r = ((k,[a],n,z,some s),4) ∧
      Reached b hash m t fallback k e n word a z s] := by
  obtain ⟨a,hit⟩ := Branch.issuing b k e nz
  obtain ⟨z,s,h⟩ := reached_from b hash m t fallback k e n word hit ne
  exact (prEvent_pos_iff _ _).mpr ⟨_,h.replay,a,z,s,rfl,h⟩

/-- No prescribed key, signing draw or fresh nonce in the hypothesis. -/
theorem fresh_positive :
    0 < Pr{let r ← Game}[∃ n : Replay.Nonce32, n ≠ m ∧ ∃ a z s,
      r = ((1,[a],n,z,some s),4) ∧ Reached b hash m t fallback 1 1 n word a z s] := by
  obtain ⟨u,ne⟩ := exists_ne m
  have h := positive b hash m t fallback 1 1 u word (by decide) ne
  exact lt_of_lt_of_le h (prEvent_mono _ _ _ (fun _ ok => ⟨u,ne,ok⟩))

end DeviceBinding.SharpDate.Honest.Online.Warm

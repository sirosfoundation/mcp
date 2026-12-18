-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayWarmPositive

/-! The same strategy at tape zero also admits an accepted output
with an actual signed explanation but no replay siblings. This is a
miss by this reader on the retained cache, not a forgery. -/

namespace DeviceBinding.SharpDate.Honest.Online.Warm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32)
    (fallback : Packet) [DecidableEq Address] (word : FieldWord)
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request
local notation "V" => strategy b hash m 0 fallback
local notation "P" => Registration.parameters (R) 1
local notation "L" => Registration.policy (R) (P)
local notation "Q" => Replay.nonce32 m
local notation "Orig" => Keyed.Sample.original (R) (V)
local notation "Game" => Keyed.Sample.play (R) (V) 3 none
local notation "T" => Privacy.Row.initial b hash m word
local notation "C" => ask b hash m

omit [DecidableEq Address] in
private theorem at_cell (p : Parameters)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (hp : p = Fixture.sharp b) (hw : w = Fixture.tag b) :
    queries p D Q hash cyclic w (Branch.draw 0) 2 = Privacy.Row.cell b hash m := by
  subst p w
  rfl

structure Repeated (a : Entry ℕ) (z : Replay.Decor) (runs : ℕ) : Prop where
  reply : issue (P) 1 (L) 1 b.g 1 = some a
  log : Logged (P) 1 (L) 1 b.g a
  original : (1,[a],m,z) ∈ support Orig
  replay : ((1,[a],m,z,none),runs) ∈ support Game
  prefix_mem : (some a.reply,T,[a]) ∈ support (start (P) 1 (L) C)
  trial_mem : ((z,none),runs) ∈ support (Replay.trial (P) D Q hash T
    (Replay.threeCalls (P) D Q hash (R).cyclic (Branch.wallet b a.reply) (Branch.draw 0)) 3)
  reread : z.2 2 = word
  accepted : Replay.Accepted (P) D Q hash 1 z
  explained : Keyed.Supported (P) D 1 (L) [a] z.1
  miss : Keyed.Sample.FrameMiss (R) (V) ((1,[a],m,z,none),runs)

theorem repeated :
    ∃ a z runs, Repeated b hash m fallback word a z runs := by
  obtain ⟨a,hs,w⟩ := (fixture_calls b).1
  obtain ⟨params,policy⟩ := Privacy.PairTest.unchanged_at_one b
  have hit : issue (P) 1 (L) 1 b.g 1 = some a := by
    rw [policy,params]
    exact hs
  obtain ⟨_,inp,_,log,ok⟩ := Branch.ready b 1 1 0 hit
  rw [inp] at w
  let holder := Branch.wallet b a.reply
  let tape := Branch.draw 0
  let step := Replay.threeCalls (P) D Q hash (R).cyclic holder tape
  have old : T (queries (P) D Q hash (R).cyclic holder tape 2) = some word := by
    exact (congrArg T (at_cell b hash m (P) (R).cyclic holder params w)).trans
      (Privacy.Row.present b hash m word)
  obtain ⟨⟨⟨z,s⟩,runs⟩,mem⟩ := support_nonempty (Replay.trial (P) D Q hash T step 3)
  have no : s = none := occupied_none (P) D Q hash (R).cyclic holder tape T 2
    (fun h => Option.some_ne_none word (old.symm.trans h)) mem
  subst s
  have forced : z.2 2 = word :=
    (forced_reply (P) D Q hash (R).cyclic holder tape T 2 word).mpr old _ mem
  have pre := supported b hash m 1 1 word hit
  obtain ⟨orig,play⟩ := reached_both b hash m 0 fallback 1 1 m word hit (z,none) runs mem
  have zmem : z ∈ support (Replay.original (P) D Q hash T step) := by
    have law := Replay.original_law (P) D Q hash T step 3
      (Replay.three_budget (P) D Q hash (R).cyclic holder tape)
    rw [← support_eq_of_evalDistEq law,support_map]
    exact ⟨_,mem,rfl⟩
  obtain ⟨acc,exactPacket⟩ := Replay.original_pass (P) D Q hash (R).cyclic holder tape T 1 ok zmem
  have eq : a.input = Keyed.subject (P) holder :=
    inp.trans (Prod.ext (one_smul (BLSScalar) b.g).symm rfl)
  obtain ⟨all,subject⟩ := Keyed.single_row (P) holder 1 (L) log eq
  have found : Keyed.selectRow (P) [a] holder ≠ none :=
    fun h => (Keyed.absent _ _ _).mp h subject
  obtain ⟨c,scan⟩ := Option.ne_none_iff_exists'.mp found
  have row := Keyed.selectRow_sound (P) 1 (L) [a] all holder scan
  refine ⟨a,z,runs,hit,log,orig,play,pre,mem,forced,acc,?_,acc,?_⟩
  · refine ⟨holder,tape.rho,c,ok.issued,row,?_,ok.lower,ok.upper⟩
    rw [exactPacket]
    rfl
  · rintro ⟨s',_,_,_,_,hs',_⟩
    cases hs'

theorem repeated_positive :
    0 < Pr{let r ← Game}[∃ a z runs, r = ((1,[a],m,z,none),runs) ∧
      Repeated b hash m fallback word a z runs] := by
  obtain ⟨a,z,runs,h⟩ := repeated b hash m fallback word
  exact (prEvent_pos_iff _ _).mpr ⟨_,h.replay,a,z,runs,rfl,h⟩

end DeviceBinding.SharpDate.Honest.Online.Warm

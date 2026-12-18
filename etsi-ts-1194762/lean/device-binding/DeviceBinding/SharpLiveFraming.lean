-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveEndpoint
import DeviceBinding.SharpSampleFrame
import DeviceBinding.SharpReplayReachable

/-! The honest online experiment uses the same keyed frame and issuance
test as the arbitrary prover. The successful record exists even if
replay cannot find a sibling. The stronger common witness is tied to
the saved output and to the replies read from the final table. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (x : BLSScalar) (policy : Policy Raw) (h : BLSScalar)

/-- Any released packet has a supporting issuance. -/
def Backed (z : Monitored Raw) : Prop :=
  ∀ o, z.1.result.1 = some o → Supported p d x policy z.1.log o

/-- This witness uses both actual readers and the full signed coordinate. -/
def OnFrame (z : Monitored Raw) : Prop :=
  ∃ n r, z.1.nonce = some n ∧ z.2.1 = some r ∧ readRecorded p d hash z.1 = some r.1 ∧
    Replay.Accepted p d n hash x r.1 ∧ Framed p d n hash x policy z.1.log r

structure Accounted (z : Monitored Raw) : Prop where
  row : Backed p d x policy z
  reader : OnFrame p d hash x policy z ↔ Matches p d hash x policy h z
  honest : ¬ Wins p x z.1.log (answerOf p d hash z.1.nonce z.2.1)

theorem no_packet {z : Monitored Raw} (none_out : z.1.result.1 = none)
    (none_saved : z.2.1 = none) : Accounted p d hash x policy h z := by
  constructor
  · intro o ho
    cases none_out.symm.trans ho
  · constructor
    · rintro ⟨_,_,_,got,_⟩
      cases none_saved.symm.trans got
    · rintro ⟨_,_,_,_,_,_,got,_⟩
      cases none_saved.symm.trans got
  · rw [none_saved]
    cases z.1.nonce <;> simp [answerOf,Wins]

variable (n : PluginNonce) (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (start : Table) (a : Entry Raw) (r : Draw d)
    [DecidableEq Address]
local notation "W" => credential h a.input a.reply
local notation "P" => Replay.threeCalls p d n hash cyclic W r
local notation "T" => Replay.trial p d n hash start P 3
local notation "Z" => fun y => Prod.fst (annotate d a n r (save p d n hash start y))

theorem on_release {m : Raw} {pk : BlsG1}
    (log : Logged p x policy m pk a) (input : a.input = subject p W)
    (go : keep p W r.t r.rho = true) (ready : Ready p d W x)
    {z} (hz : z ∈ support T) : Accounted p d hash x policy h (Z z) := by
  have yes := eligible p d W x r ready go
  obtain ⟨logged,mem⟩ := single_row p W x policy log input
  have orig : z.1.1 ∈ support (Replay.original p d n hash start P) := by
    rw [← support_eq_of_evalDistEq (Replay.original_law p d n hash start P 3
      (Replay.three_budget p d n hash cyclic W r)),support_map]
    exact ⟨z,hz,rfl⟩
  obtain ⟨accepted,packet⟩ := Replay.original_pass p d n hash cyclic W r start x yes orig
  have scan : selectRow p [a] W ≠ none := fun eq => (absent _ _ _).mp eq mem
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp scan
  have backed : Backed p d x policy (Z z) := by
    intro o ho
    change some z.1.1.1 = some o at ho
    rw [← Option.some.inj ho]
    refine ⟨W,r.rho,b,ready.issued,selectRow_sound p x policy [a] logged W hb,?_,
      ready.lower,ready.upper⟩
    rw [packet]
    rfl
  have read : readRecorded p d hash (Z z).1 = some z.1.1 :=
    (save_reads p d n hash cyclic W r start go hz).2
  cases hs : z.1.2 with
  | none =>
    have zero : answerOf p d hash (Z z).1.nonce (Z z).2.1 = none := by
      change submit p d n hash z.1 = none
      rw [submit,hs,Option.map_none]
    refine ⟨backed,iff_of_false ?_ ?_,by rw [zero]; exact fun h => h⟩
    · rintro ⟨u,v,_,eq,_,_,s,_,_,_,_,got,_⟩
      have e : z.1 = v := Option.some.inj eq
      cases hs.symm.trans ((congrArg Prod.snd e).trans got)
    · rintro ⟨_,_,_,_,_,_,_,_,_,got⟩
      cases zero.symm.trans got
  | some s =>
    have found : Replay.Found p d n hash z.1.1 z.1.2 :=
      ⟨s,hs,(Replay.same_tape p d n hash cyclic W r start hz hs).1⟩
    obtain ⟨delivered,actual⟩ :=
      honest_delivered p d n hash cyclic W r x start yes policy [a] logged mem hz found
    have result : answerOf p d hash (Z z).1.nonce (Z z).2.1 =
        some (.credential W r.rho) := actual
    refine ⟨backed,iff_of_true ?_ ?_,?_⟩
    · exact ⟨n,z.1,rfl,rfl,read,accepted,
        delivered_frame p d n hash x policy [a] z.1 accepted delivered⟩
    · exact ⟨a,n,z.1,r.rho,rfl,rfl,rfl,read,delivered,result⟩
    · rw [result]
      exact fun bad => bad.2 mem

end DeviceBinding.SharpDate.Keyed.Live

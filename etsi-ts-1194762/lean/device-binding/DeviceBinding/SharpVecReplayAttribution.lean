-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecReplayAudit
import DeviceBinding.SharpVecAuditClient

/-! The two calls, successful log, original presentation and selected
credential refer to one run. The matching log row is the first with the
same holder point and complete encoded vector, including duplicate inputs. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Raw : Type} (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (i j : Holder L Raw)
    (nonce : ProbComp PluginNonce) (initial : Table L N D) (side : Bool)
    [DecidableEq (Address L N D)]
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "P" => auditReal p hash cyclic x policy i j nonce initial side

def Attributed (z : AuditView L N D Raw) : Prop :=
  ∃ (e f : BLSScalar) (a b : Entry L Raw) (n : PluginNonce) (r : Draw p)
    (v : Privacy.Full L N D) (u : Replay.Saved L N D),
    I e = some a ∧ J f = some b ∧
    z.1.1 = evidence p x policy initial (some a.reply,some b.reply) (ledger i j e f) ∧
    z.1.1.log = [a,b] ∧ n ∈ support nonce ∧ r ∈ support (draws p) ∧
    keep p (chosen i j a b side) r.t r.rho = true ∧
    z.1.2 = some (n,v) ∧ Passed v ∧ v.1.1 = prepared p n hash (chosen i j a b side) r ∧
    z.2.1 = some u ∧ v.1.2 = restore p n hash initial u.1 ∧
    retain p n hash v.1.2 = some u.1 ∧ Replay.Accepted p n hash x u.1 ∧
    Replay.Fresh p n hash initial u.1.1 ∧ z.2.2 = 4 ∧
    FirstMatch p n hash x policy i j a b side r.rho u ∧
    Keyed.Framed p n hash x policy z.1.1.log u

local notation "Matches" => Attributed p hash x policy i j nonce initial side

theorem attributed_siblings {z} (h : Matches z) : z.2.1.bind Prod.snd ≠ none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hu,_,_,_,_,_,⟨_,hs,_⟩,_⟩ := h
  rw [hu,Option.bind_some,hs]
  exact Option.some_ne_none _

variable (setup : Setup p x) (left : Cleared p policy i) (right : Cleared p policy j)
include setup left right

theorem auditReal_support {z} (hz : z ∈ support P) :
    ((z.2.2 = 0 ∧ z.2.1 = none ∧ ¬ ReachedWith Passed z.1) ∨
      (ReachedWith Passed z.1 ∧ (z.2.2 = 1 ∨ z.2.2 = 4))) ∧
    (z.2.1.bind Prod.snd ≠ none ↔ Matches z) := by
  have back := attributed_siblings p hash x policy i j nonce initial side (z := z)
  rw [auditReal_law,mem_support_bind_iff] at hz
  obtain ⟨e,_,h⟩ := hz
  rw [mem_support_bind_iff] at h
  obtain ⟨f,_,h⟩ := h
  by_cases miss : I e = none ∨ J f = none
  · rw [audit_refused p hash cyclic x policy i j nonce initial side e f miss,
      support_pure,Set.mem_singleton_iff] at h
    subst z
    exact ⟨.inl ⟨rfl,rfl,fun hit => hit.2⟩,fun got => False.elim (got rfl),back⟩
  obtain ⟨a,hi⟩ := Option.ne_none_iff_exists'.mp (show I e ≠ none from fun h => miss (.inl h))
  obtain ⟨b,hj⟩ := Option.ne_none_iff_exists'.mp (show J f ≠ none from fun h => miss (.inr h))
  obtain ⟨ha,ui,wi⟩ := row_ready p x policy setup i left e hi
  obtain ⟨hb,uj,wj⟩ := row_ready p x policy setup j right f hj
  have ready : Ready p (chosen i j a b side) x := by
    cases side
    · exact wi
    · exact wj
  have log : (evidence p x policy initial (some a.reply,some b.reply) (ledger i j e f)).log =
      [a,b] := by
    change successful p x policy (ledger i j e f) = [a,b]
    rw [ledger_log,hi,hj]
    rfl
  rw [audit_issued p hash cyclic x policy i j nonce initial side e f a b hi hj ui uj,
    mem_support_bind_iff] at h
  obtain ⟨n,hn,h⟩ := h
  rw [support_map] at h
  obtain ⟨y,hy,rfl⟩ := h
  rw [audited,mem_support_bind_iff] at hy
  obtain ⟨r,hr,hy⟩ := hy
  refine ⟨?_,?_,back⟩
  · rcases auditAt_support p n hash cyclic _ initial x ready r hy with ⟨zero,empty,stop⟩ | ⟨pass,count⟩
    · refine .inl ⟨zero,empty,fun hit => ?_⟩
      have reject : y.1.2.1 ≠ none := hit.2.1
      exact reject (congrArg Prod.fst stop)
    · exact .inr ⟨⟨congrArg List.length log,pass⟩,count⟩
  · intro got
    obtain ⟨u,hu,hit⟩ := (auditAt_match p n hash cyclic initial x policy i j a b side
      left right ha hb ready r hy).mp got
    have present : u.2 ≠ none := by
      change y.2.1.bind Prod.snd ≠ none at got
      rw [hu,Option.bind_some] at got
      exact got
    obtain ⟨go,front,rest,ret,accept,pass,_,all⟩ :=
      auditAt_saved p n hash cyclic _ initial x ready r hy hu
    obtain ⟨four,clear⟩ := all present
    have frame := first_framed p n hash x policy i j a b side r.rho u accept hit
    exact ⟨e,f,a,b,n,r,_,u,hi,hj,rfl,log,hn,hr,go,rfl,pass,front,hu,rest,ret,
      accept,clear,four,hit,log.symm ▸ frame⟩

theorem auditReal_attributed {z} (hz : z ∈ support P) :
    z.2.1.bind Prod.snd ≠ none ↔ Matches z :=
  (auditReal_support p hash cyclic x policy i j nonce initial side setup left right hz).2

end DeviceBinding.SharpVec.Honest.Online.Common

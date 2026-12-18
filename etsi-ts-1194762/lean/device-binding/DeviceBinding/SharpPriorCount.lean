-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPriorSample
import DeviceBinding.SharpPriorAuditSupport

/-! The two-call audit spends between one and four complete executions
on a released packet. All stops cost zero executions. This concerns the
replay counter alone, leaving both signing calls in place. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

open Socket.Credential Socket.FirstAccepting.RunLimit Rewinding
open Privacy.Sampled (Scope Inputs)

variable {Raw : Type} [DecidableEq Address]

section One

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (initial : Table)
local notation "P" => Replay.threeCalls p d n hash cyclic w
local notation "T" => Replay.trial p d n hash initial
local notation "C" => Replay.cappedTrial p d n hash initial

private theorem trial_pos (r : Draw d) {y} (hy : y ∈ support (T (P r) 3)) :
    0 < y.2 := by
  rw [Replay.trial,support_map] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  rw [Replay.full,Trace.replay,support_eq_of_evalDistEq
    (ResetPolicy.attempt_eagerTable fixedTape _ _)] at hz
  simp only [Trace.on_table,mem_support_bind_iff] at hz
  obtain ⟨F,_,c,_,hz⟩ := hz
  split at hz
  · rw [support_map] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    rw [← Nat.zero_add 1,counted_run_add F _ 0 1,support_map] at ht
    obtain ⟨u,_,rfl⟩ := ht
    exact Nat.succ_pos u.2
  · rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact Nat.zero_lt_one

private theorem capped_pos (r : Draw d) {y} (hy : y ∈ support (C (P r) 3 3)) :
    0 < y.2 := by
  rw [support_eq_of_evalDistEq (Replay.capped_law p d n hash initial (P r) 3 3),
    support_map] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  unfold keepOriginal
  split
  · exact Nat.succ_pos 3
  · exact trial_pos p d n hash cyclic w initial r hz

theorem audited_count {z} (hz : z ∈ support (audited p d n hash cyclic w initial)) :
    z.2.2 ≤ 4 ∧ (0 < z.2.2 ↔ z.1.2.1 ≠ none) := by
  rw [audited,mem_support_bind_iff] at hz
  obtain ⟨r,_,hz⟩ := hz
  unfold auditAt at hz
  split at hz
  · rw [support_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    have pos := capped_pos p d n hash cyclic w initial r hy
    exact ⟨Replay.capped_support p d n hash initial (P r) 3 3 hy,
      iff_of_true pos (Option.some_ne_none _)⟩
  · rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    simp

theorem auditAt_fresh (x : BLSScalar) (ready : Ready p d w x) (r : Draw d)
    (go : keep p w r.t r.rho = true)
    (fresh : ∀ i, initial (queries p d n hash cyclic w r i) = none)
    {z} (hz : z ∈ support (auditAt p d n hash cyclic w initial r)) :
    z.2.2 = 4 := by
  simp only [auditAt,ite_eq_left go,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rw [support_eq_of_evalDistEq (Replay.capped_law p d n hash initial (P r) 3 3),
    trial_fresh p d n hash cyclic w r initial fresh,support_map] at hy
  obtain ⟨v,hv,rfl⟩ := hy
  have runs := Replay.HonestRun.four p d n hash cyclic w r x (eligible p d w x r ready go) hv
  change (keepOriginal (3 + 1) v).2 = 4
  simp [keepOriginal,runs]

end One

def PacketShown (z : AuditView Raw) : Prop :=
  ∃ n v, z.1.2 = some (n,v) ∧ v.1.2.1 ≠ none

section Fixed
variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table) (side : Bool)

private theorem presented (answers : Replies) (n : PluginNonce) (v : Audited)
    (hv : some (n,v) ∈ support (auditProceed p d hash cyclic policy i j nonce initial side answers)) :
    ∃ w, v ∈ support (audited p d n hash cyclic w initial) := by
  unfold auditProceed at hv
  split at hv
  · split at hv
    · rw [mem_support_bind_iff] at hv
      obtain ⟨m,_,hm⟩ := hv
      rw [support_map] at hm
      obtain ⟨z,hz,eq⟩ := hm
      have pair : (m,z) = (n,v) := Option.some.inj eq
      cases pair
      exact ⟨_,hz⟩
    · simp at hv
  · simp at hv

theorem auditReal_count {z}
    (hz : z ∈ support (auditReal p d hash cyclic x policy i j nonce initial side)) :
    z.2.2 ≤ 4 ∧ (0 < z.2.2 ↔ PacketShown z) := by
  rw [auditReal_law,mem_support_bind_iff] at hz
  obtain ⟨e,_,he⟩ := hz
  rw [mem_support_bind_iff] at he
  obtain ⟨f,_,hf⟩ := he
  simp only [auditCoins,support_map] at hf
  obtain ⟨out,hout,rfl⟩ := hf
  rcases out with _|⟨n,v⟩
  · simp [keepView,PacketShown]
  · obtain ⟨w,hw⟩ := presented p d hash cyclic policy i j nonce initial side _ n v hout
    obtain ⟨le,pos⟩ := audited_count p d n hash cyclic w initial hw
    refine ⟨le,pos.trans ?_⟩
    constructor
    · exact fun present => ⟨n,Privacy.scored p d n hash x v.1,rfl,present⟩
    · rintro ⟨m,y,h,present⟩
      have eq : Privacy.scored p d n hash x v.1 = y :=
        (Prod.mk.inj (Option.some.inj h)).2
      subst y
      exact present

end Fixed

theorem sampleAudit_count (s : Scope) (R : Registration Raw) (i j : Inputs Raw)
    (side : Bool) {z} (hz : z ∈ support (sampleAudit s R i j side)) :
    z.2.2 ≤ 4 ∧ (z.2.2 = 0 ↔ ¬ PacketShown z) ∧ (0 < z.2.2 ↔ PacketShown z) := by
  rw [sampleAudit_law,mem_support_bind_iff] at hz
  obtain ⟨k,_,hr⟩ := hz
  let p := R.parameters k
  obtain ⟨le,pos⟩ := auditReal_count p (s.range p) s.hash R.cyclic k (R.policy p)
    (holderAt i p) (holderAt j p) (s.nonce p) (s.prior p) side hr
  exact ⟨le,by rw [← pos]; omega,pos⟩

end DeviceBinding.SharpDate.Honest.Online.Common.Prior

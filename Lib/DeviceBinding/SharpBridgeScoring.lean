-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeDecision
import DeviceBinding.SharpBridgeProgram

/-! The installed client's original trial and the inspected wallet have
the same two scoring events on support. The single successful entry,
when present, is derived from the signing attempt. No admission premise
is required for this comparison. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec
open Honest Honest.Online Privacy.Sampled Keyed
open Profile.Lookups (State)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) [DecidableEq Address]

omit [DecidableEq Address] in
private theorem success_of_log (p : Parameters) (x : BLSScalar)
    (a : Entry Raw) (n : PluginNonce) (result : Honest.Result)
    (logged : Logged p x (R.policy p) (i.raw p) (i.point p) a) :
    Honest.Accepted p (r.range p) n r.hash x result ↔
      Success p (r.range p) r.hash x (R.policy p) (i.raw p) (i.point p)
        (recorded a n result) := by
  refine ⟨recorded_success _ _ _ _ _ _ _ a n result logged,?_⟩
  rintro ⟨_,m,_,_,hm,yes,_⟩
  have eq : n = m := Option.some.inj hm
  subst m
  exact yes

local notation "V" => strategy R r i dummy path

theorem scoring (z : Sample.Recorded.Plain Raw State Replay.Nonce32)
    (hz : z ∈ support (Sample.Recorded.plain R V)) :
    (Replay.Accepted (R.parameters z.2.1) (r.range (R.parameters z.2.1))
        (Replay.nonce32 z.2.2.2.1) r.hash z.2.1 z.2.2.2.2 ↔
      accepts r i (inspect r (R,z))) ∧
    (Sample.Recorded.contact R V z ↔
      (accepts r i (inspect r (R,z)) ∧ contact r (inspect r (R,z)))) := by
  rw [Sample.Recorded.plain,mem_support_bind_iff] at hz
  obtain ⟨k,_,hz⟩ := hz
  let p := R.parameters k
  rw [Sample.Recorded.originalAt,mem_support_bind_iff] at hz
  obtain ⟨state,hpre,hn⟩ := hz
  change state ∈ support (start p k (R.policy p) (Profile.Lookups.client path i)) at hpre
  rw [Profile.Lookups.client,ReadList.start_law,mem_support_bind_iff] at hpre
  obtain ⟨⟨ws,prior⟩,_,he⟩ := hpre
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    Profile.Lookups.request] at he
  obtain ⟨e,_,rfl⟩ := he
  cases hs : issue p k (R.policy p) (i.raw p) (i.point p) e with
  | none =>
    rw [hs] at hn
    simp only [Option.map_none,Option.toList_none,mem_support_bind_iff,support_map] at hn
    obtain ⟨n,_,o,ho,rfl⟩ := hn
    have rejected := stop_not_accepted p (r.range p) (Replay.nonce32 n) r.hash k prior dummy
      (o := o) ho
    have no : ¬ accepts r i (inspect r
        (R,((ws,none),prior),k,[],n,o)) := by
      rw [refusal]
      simp [accepts,Success,Honest.stopped]
    exact ⟨iff_of_false rejected no,
      iff_of_false (fun h => rejected h.1) (fun h => no h.1)⟩
  | some a =>
    rw [hs] at hn
    simp only [Option.map_some,Option.toList_some,mem_support_bind_iff,support_map] at hn
    obtain ⟨n,_,o,_,rfl⟩ := hn
    have log := (exact_entry p k (R.policy p) (i.raw p) (i.point p) e hs).2
    have ok := success_of_log R r i p k a (Replay.nonce32 n)
      (decode p (r.range p) (Replay.nonce32 n) r.hash prior o) log
    exact ⟨(accepted_decode p (r.range p) (Replay.nonce32 n) r.hash k prior o).trans ok,
      (contact_decode p (r.range p) (Replay.nonce32 n) r.hash k prior o).trans
        (and_congr_left' ok)⟩

end DeviceBinding.SharpDate.Bridge

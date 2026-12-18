-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSetupRaw

/-! Raw aliases at the value delivered for the submitted credential.
Only the scanned successful row and the admitted fibre at its own
holder point matter. A second admitted value need not itself have
been requested. Repeated signatures remain separate log entries. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Honest
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (x : BLSScalar) (policy : Policy Raw) (log : Online.Log Raw)

/-- A different raw input admitted at the same holder point and
encoding to the very value returned by the reader. -/
def RawAlias (w : Credential) (a : Entry Raw) : Prop :=
  ∃ m, m ≠ a.raw ∧ policy.admits m (subject p w).1 = true ∧
    policy.encode m = some w.value

theorem alias_request (w : Credential) (a : Entry Raw) (row : Record p x policy log w a) :
    RawAlias p policy w a ↔
      ∃ m, m ≠ a.raw ∧ Honest.request policy m (subject p w).1 = some (subject p w) := by
  constructor
  · rintro ⟨m,ne,ok,enc⟩
    exact ⟨m,ne,(request_iff _ _ _ _).mpr ⟨ok,row.exact.2.2.2.2.1,rfl,enc⟩⟩
  · rintro ⟨m,ne,req⟩
    obtain ⟨ok,_,_,enc⟩ := (request_iff _ _ _ _).mp req
    exact ⟨m,ne,ok,enc⟩

theorem alias_not_identified (w : Credential) (a : Entry Raw)
    (row : Record p x policy log w a) (otherRaw : RawAlias p policy w a) :
    ¬ Identified p policy log w a := by
  obtain ⟨m,ne,req⟩ := (alias_request p x policy log w a row).mp otherRaw
  exact fun identified => ne ((identified.1 m).mp req)

theorem identified_iff (w : Credential) (a : Entry Raw)
    (rows : ∀ b ∈ log, Logged p x policy b.raw b.input.1 b)
    (signed : Issued p w x) (row : Record p x policy log w a) :
    Identified p policy log w a ↔ ¬ RawAlias p policy w a := by
  refine ⟨fun id otherRaw => alias_not_identified p x policy log w a row otherRaw id,?_⟩
  intro unique
  have req := Online.RawAt.logged_request p x policy (rows a row.member)
  rw [row.key] at req
  have fixed : ∀ m, Honest.request policy m (subject p w).1 = some (subject p w) ↔
      m = a.raw := by
    intro m
    refine ⟨fun hm => ?_,fun eq => eq.symm ▸ req⟩
    by_contra ne
    exact unique ((alias_request p x policy log w a row).mpr ⟨m,ne,hm⟩)
  refine ⟨fixed,fun b hb key => ?_⟩
  have other := Online.RawAt.logged_request p x policy (rows b hb)
  rw [key] at other
  exact ⟨(fixed b.raw).mp other,
    Online.RawAt.same_reply p x policy w signed (rows b hb) key⟩

/-- This records a successful composition witness even in the event
where the raw value is not uniquely identified. -/
def FramedAlias (r : Replay.Saved) : Prop :=
  Framed p d n hash x policy log r ∧
  ∃ w rho a, submit p d n hash r = some (.credential w rho) ∧
    Record p x policy log w a ∧ RawAlias p policy w a

variable (r : Replay.Saved)
local notation "Alias" => FramedAlias p d n hash x policy log r
local notation "Frame" => Framed p d n hash x policy log r
local notation "RawOK" => UniqueRaw p d n hash x policy log r

theorem alias_not_unique (aliased : Alias) : ¬ RawOK := by
  obtain ⟨_,w,rho,a,out,row,bad⟩ := aliased
  rintro ⟨_,w',rho',a',out',row',id⟩
  cases Option.some.inj (out.symm.trans out')
  have eq := Option.some.inj (row.chosen.symm.trans row'.chosen)
  subst a'
  exact alias_not_identified p x policy log w a row bad id

theorem unique_iff_no_alias
    (rows : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a) :
    RawOK ↔ Frame ∧ ¬ Alias := by
  refine ⟨fun ok => ⟨ok.1,fun bad => alias_not_unique p d n hash x policy log r bad ok⟩,?_⟩
  rintro ⟨frame,no⟩
  refine ⟨frame,?_⟩
  have held := frame
  obtain ⟨_,w,rho,a,_,_,_,out,valid,row,_⟩ := frame
  exact ⟨w,rho,a,out,row,(identified_iff p x policy log w a rows valid.signed row).mpr
    (fun otherRaw => no ⟨held,w,rho,a,out,row,otherRaw⟩)⟩

theorem alias_uncertain (aliased : Alias) : ¬ HolderEncoding policy log := by
  obtain ⟨_,w,_,a,_,row,m,ne,admit,enc⟩ := aliased
  intro h
  have inj := h a row.member
  rw [row.key] at inj
  exact ne (inj m a.raw w.value admit row.exact.2.2.2.1 enc row.encoding)

end DeviceBinding.SharpDate.Keyed

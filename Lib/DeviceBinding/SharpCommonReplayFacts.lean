-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonReplay
import DeviceBinding.SharpHonestExact
import DeviceBinding.SharpKeyedExact
import DeviceBinding.SharpKeyedExplains

/-! A guard abort has no replay. On release the same audit saves the
original and its verifier words. Once all siblings are returned, the
actual submitted credential and opening come from the selected wallet. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) [DecidableEq Address]
local notation "E" => (fun _ : Address => (none : Option FieldWord))
local notation "P" => Replay.threeCalls p d n hash cyclic w
local notation "T" => Replay.trial p d n hash E
local notation "C" => Replay.cappedTrial p d n hash E

local notation "R" => audited p d n hash cyclic w

theorem audited_stop {z} (hz : z ∈ support R) (off : z.2.1 = none) :
    z.1.2 = (none,E) ∧ z.2.2 = 0 := by
  rw [audited,mem_support_bind_iff] at hz
  obtain ⟨r,_,hz⟩ := hz
  unfold auditAt at hz
  split at hz
  · rw [support_map] at hz
    obtain ⟨y,_,rfl⟩ := hz
    exact (Option.some_ne_none y.1 off).elim
  · rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact ⟨rfl,rfl⟩

variable (x : BLSScalar) (ready : Ready p d w x)
include ready

theorem audited_release {z} (hz : z ∈ support R) {u} (hu : z.2.1 = some u) :
    ∃ r ∈ support (draws d), keep p w r.t r.rho = true ∧
      z.1.1 = front p d n hash (walletPoints p n w r.t r.rho) ∧
      z.1.2 = restore p d n hash E u.1 ∧
      (u,z.2.2) ∈ support (T (P r) 3) := by
  rw [audited,mem_support_bind_iff] at hz
  obtain ⟨r,hr,hz⟩ := hz
  unfold auditAt at hz
  split at hz
  · rename_i go
    rw [support_map] at hz
    obtain ⟨⟨y,k⟩,hy,rfl⟩ := hz
    have e : y = u := Option.some.inj hu
    subst y
    rw [support_eq_of_evalDistEq (Replay.HonestRun.four_capped p d n hash cyclic w r x
      (eligible p d w x r ready go))] at hy
    exact ⟨r,hr,go,rfl,rfl,hy⟩
  · rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact (Option.some_ne_none u hu.symm).elim

theorem audited_count {z} (hz : z ∈ support R) :
    z.2.2 = if z.2.1.isSome then 4 else 0 := by
  cases hu : z.2.1 with
  | none => exact (audited_stop p d n hash cyclic w hz hu).2
  | some u =>
    obtain ⟨r,_,go,_,_,hr⟩ := audited_release p d n hash cyclic w x ready hz hu
    exact Replay.HonestRun.four p d n hash cyclic w r x (eligible p d w x r ready go) hr

theorem audited_reads {z} (hz : z ∈ support R) :
    retain p d n hash z.1.2 = z.2.1.map Prod.fst ∧
    (z.2.1 = none ↔ z.1.2.1 = none) ∧ (z.2.1 = none → z.1.2.2 = E ∧ z.2.2 = 0) := by
  cases hu : z.2.1 with
  | none =>
    obtain ⟨empty,count⟩ := audited_stop p d n hash cyclic w hz hu
    rw [empty]
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl⟩,fun _ => ⟨rfl,count⟩⟩
  | some u =>
    obtain ⟨r,_,go,_,eq,hr⟩ := audited_release p d n hash cyclic w x ready hz hu
    rw [eq]
    exact ⟨(save_reads p d n hash cyclic w r E go hr).2,by simp [restore],by simp⟩

theorem audited_exact {Raw : Type} (policy : Policy Raw) (a : Entry Raw)
    (logged : Logged p x policy a.raw a.input.1 a) (subject : Keyed.subject p w = a.input)
    {z} (hz : z ∈ support R) {u} (hu : z.2.1 = some u) (good : u.2 ≠ none) :
    Keyed.Framed p d n hash x policy [a] u ∧
    ∃ rho, Keyed.submit p d n hash u = some (.credential w rho) := by
  obtain ⟨r,_,go,_,_,hr⟩ := audited_release p d n hash cyclic w x ready hz hu
  have ok := eligible p d w x r ready go
  obtain ⟨s,got⟩ := Option.ne_none_iff_exists'.mp good
  have found : Replay.Found p d n hash u.1 u.2 :=
    ⟨s,got,Replay.supported p d n hash E (P r) 3 hr got⟩
  have loggedAll : ∀ b ∈ [a], Logged p x policy b.raw b.input.1 b := by
    intro b hb
    rw [List.mem_singleton.mp hb]
    exact logged
  have mem : Keyed.subject p w ∈ inputs [a] := List.mem_singleton.mpr subject
  obtain ⟨delivery,submitted⟩ := Keyed.honest_delivered p d n hash cyclic w r x E ok
    policy [a] loggedAll mem hr found
  exact ⟨Keyed.delivered_frame p d n hash x policy [a] u
    (Replay.three_pass p d n hash cyclic w r E x ok _ hr) delivery,r.rho,submitted⟩

end DeviceBinding.SharpDate.Honest.Online.Common

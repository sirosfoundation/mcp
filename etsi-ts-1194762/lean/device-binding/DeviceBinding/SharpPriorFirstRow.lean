-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPriorAuditSupport
import DeviceBinding.SharpCommonFirstRow

/-! Interpretation of a completed audit on a fixed prior. Freshness
follows from the returned siblings. Only the replay evidence is reused
from empty. The keyed decision and readback use the actual wallet cache. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

section One

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) [DecidableEq Address] (initial : Table)
local notation "E" => (fun _ : Address => (none : Option FieldWord))
local notation "P" => Replay.threeCalls p d n hash cyclic w
local notation "T" => Replay.trial p d n hash initial
local notation "C" => Replay.cappedTrial p d n hash initial

local notation "R" => audited p d n hash cyclic w initial

theorem audited_retain {z} (hz : z ∈ support R) {u} (hu : z.2.1 = some u) :
    retain p d n hash z.1.2 = some u.1 := by
  obtain ⟨r,_,go,_,view,hc⟩ := audited_release p d n hash cyclic w initial hz hu
  have original : u.1 ∈ support (Replay.original p d n hash initial (P r)) := by
    have law := Replay.capped_original p d n hash initial (P r) 3 3
      (Replay.three_budget p d n hash cyclic w r)
    rw [← support_eq_of_evalDistEq law,support_map]
    exact ⟨(u,z.2.2),hc,rfl⟩
  rw [view]
  exact (restored_reads p d n hash cyclic w r initial go original).2

variable (x : BLSScalar) (ready : Ready p d w x)
include ready

theorem audited_passed {z} (hz : z ∈ support R) {u} (hu : z.2.1 = some u) :
    Passed (Privacy.scored p d n hash x z.1) := by
  have observed : z.1 ∈ support (Privacy.withFront p d n hash cyclic w initial) := by
    rw [← support_eq_of_evalDistEq (audited_project p d n hash cyclic w initial),support_map]
    exact ⟨z,hz,rfl⟩
  rw [Privacy.score_release p d n hash cyclic w x initial ready observed]
  obtain ⟨_,_,_,_,view,_⟩ := audited_release p d n hash cyclic w initial hz hu
  simp [Passed,Privacy.reported,view,restore]

theorem completed_source {z} (hz : z ∈ support R) {u} (hu : z.2.1 = some u)
    (good : u.2 ≠ none) :
    z.2.2 = 4 ∧ Replay.Accepted p d n hash x u.1 ∧
    (∀ i, initial (Replay.key p d n hash u.1.1 i) = none) ∧
    ((z.1.1,restore p d n hash E u.1),some u,z.2.2) ∈
      support (Common.audited p d n hash cyclic w) := by
  obtain ⟨fresh,r,hr,go,prep,_,trial⟩ :=
    audited_complete p d n hash cyclic w initial hz hu good
  have ok := eligible p d w x r ready go
  refine ⟨Replay.HonestRun.four p d n hash cyclic w r x ok trial,
    Replay.three_pass p d n hash cyclic w r E x ok _ trial,fresh,?_⟩
  rw [Common.audited,mem_support_bind_iff]
  refine ⟨r,hr,?_⟩
  simp only [Common.auditAt,ite_eq_left go,support_map]
  refine ⟨(u,z.2.2),?_,?_⟩
  · rw [support_eq_of_evalDistEq (Replay.HonestRun.four_capped p d n hash cyclic w r x ok)]
    exact trial
  · rw [prep]

end One

variable {Raw : Type} (p : Parameters) (d : Request) (x : BLSScalar) (policy : Policy Raw)
    (i j : Holder Raw) (a b : Entry Raw) (side : Bool)
    (left : AlignedRow p d x policy i a) (right : AlignedRow p d x policy j b)
    (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    [DecidableEq Address] (initial : Table)
local notation "W" => choose (signedRow i a) (signedRow j b) side

include left right in
theorem audit_first {z} (hz : z ∈ support (audited p d n hash cyclic W initial)) {u}
    (hu : z.2.1 = some u) (good : u.2 ≠ none) :
    Passed (Privacy.scored p d n hash x z.1) ∧ z.2.2 = 4 ∧
    retain p d n hash z.1.2 = some u.1 ∧ Replay.Accepted p d n hash x u.1 ∧
    (∀ t, initial (Replay.key p d n hash u.1.1 t) = none) ∧
    Keyed.Selection.AtRow p d n hash x policy [a,b] u (firstRow a b side) ∧
    ∃ rho, Keyed.submit p d n hash u = some (.credential W rho) := by
  have ready : Ready p d W x := by
    cases side
    · exact left.valid
    · exact right.valid
  obtain ⟨count,accept,fresh,source⟩ :=
    completed_source p d n hash cyclic W initial x ready hz hu good
  exact ⟨audited_passed p d n hash cyclic W initial x ready hz hu,count,
    audited_retain p d n hash cyclic W initial hz hu,accept,fresh,
    Common.audit_first p d x policy i j a b side left right n hash cyclic source rfl good⟩

end DeviceBinding.SharpDate.Honest.Online.Common.Prior

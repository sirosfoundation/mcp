-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPriorAudit
import DeviceBinding.SharpHonestOccupied

/-! On the actual audit, returning siblings requires fresh lookups at
all three tagged addresses. The wallet tape and replay count then also
occur from empty. The observed wallet result still has the real prior. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

open Socket.FirstAccepting.RunLimit
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) [DecidableEq Address] (initial : Table)
local notation "E" => (fun _ : Address => (none : Option FieldWord))
local notation "P" => Replay.threeCalls p d n hash cyclic w
local notation "T" => Replay.trial p d n hash initial
local notation "C" => Replay.cappedTrial p d n hash initial

local notation "R" => audited p d n hash cyclic w initial

theorem audited_release {z} (hz : z ∈ support R) {u} (hu : z.2.1 = some u) :
    ∃ r ∈ support (draws d), keep p w r.t r.rho = true ∧
      z.1.1 = front p d n hash (walletPoints p n w r.t r.rho) ∧
      z.1.2 = restore p d n hash initial u.1 ∧
      (u,z.2.2) ∈ support (C (P r) 3 3) := by
  rw [audited,mem_support_bind_iff] at hz
  obtain ⟨r,hr,hz⟩ := hz
  unfold auditAt at hz
  split at hz
  · rename_i go
    rw [support_map] at hz
    obtain ⟨⟨y,k⟩,hy,rfl⟩ := hz
    have e : y = u := Option.some.inj hu
    subst y
    exact ⟨r,hr,go,rfl,rfl,hy⟩
  · rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact (Option.some_ne_none u hu.symm).elim

private theorem kept (r : Draw d) {y} (hy : y ∈ support (C (P r) 3 3)) (good : y.1.2 ≠ none) :
    y ∈ support (T (P r) 3) := by
  rw [support_eq_of_evalDistEq (Replay.capped_law p d n hash initial (P r) 3 3),
    support_map] at hy
  obtain ⟨v,hv,rfl⟩ := hy
  unfold keepOriginal at good ⊢
  split
  · rename_i over
    rw [ite_eq_left over] at good
    exact (good rfl).elim
  · exact hv

theorem audited_complete {z} (hz : z ∈ support R) {u} (hu : z.2.1 = some u)
    (good : u.2 ≠ none) :
    (∀ i, initial (Replay.key p d n hash u.1.1 i) = none) ∧
    ∃ r ∈ support (draws d), keep p w r.t r.rho = true ∧
      z.1.1 = front p d n hash (walletPoints p n w r.t r.rho) ∧
      z.1.2 = restore p d n hash initial u.1 ∧
      (u,z.2.2) ∈ support (Replay.trial p d n hash E (P r) 3) := by
  obtain ⟨r,hr,go,prep,view,hc⟩ := audited_release p d n hash cyclic w initial hz hu
  have ht := kept p d n hash cyclic w initial r hc good
  have fresh : ∀ i, initial (queries p d n hash cyclic w r i) = none := by
    intro i
    by_contra hit
    exact good (occupied_none p d n hash cyclic w r initial i hit ht)
  obtain ⟨s,got⟩ := Option.ne_none_iff_exists'.mp good
  obtain ⟨_,a,_,orig,_⟩ := Replay.same_tape p d n hash cyclic w r initial ht got
  have packet : u.1.1 = Replay.respond p d n hash cyclic w r a := congrArg Prod.fst orig
  rw [trial_fresh p d n hash cyclic w r initial fresh] at ht
  rw [packet,Replay.respond_key]
  exact ⟨fresh,r,hr,go,prep,view,ht⟩

theorem audited_occupied {z} (hz : z ∈ support R) {u} (hu : z.2.1 = some u)
    (i : Fin 3) (hit : initial (Replay.key p d n hash u.1.1 i) ≠ none) :
    u.2 = none := by
  by_contra good
  exact hit ((audited_complete p d n hash cyclic w initial hz hu good).1 i)

end DeviceBinding.SharpDate.Honest.Online.Common.Prior

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecAudit
import DeviceBinding.SharpVecCommonRate
import DeviceBinding.SharpVecReplayRates

/-! The guard is checked before invoking replay. A prior hit concerns
the actual three wallet lookups on that draw, with their existing replies. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open SharpDate.Replay.HonestRun (hitRate)
open SharpDate.Replay.HonestRun.Pad (price)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Credential L) [DecidableEq (Address L N D)]
    (initial : Table L N D) (x : BLSScalar)
    (ready : Ready p w x) (r : Draw p)
local notation "Q" => queries p n hash cyclic w r
local notation "P" => Replay.threeCalls p n hash cyclic w r
local notation "C" => Replay.cappedTrial p n hash initial P 3 3
local notation "T" => auditAt p n hash cyclic w initial r

include ready

theorem auditAt_rates :
    Pr{let z ← T}[z.2.1.bind Prod.snd ≠ none] =
        (if keep p w r.t r.rho ∧ (∀ i, initial (Q i) = none) then hitRate else 0) ∧
    Pr{let z ← T}[z.2.2 = 4] =
        (if keep p w r.t r.rho then price (initial ∘ Q) else 0) := by
  by_cases go : keep p w r.t r.rho = true
  · rw [auditAt,ite_eq_left go,prEvent_map,prEvent_map]
    simp only [go,true_and,ite_true,Option.bind_some,← Option.isSome_iff_ne_none]
    exact ⟨Bridge.return_rate p n hash cyclic w r initial x ready go,
      Bridge.count_rate p n hash cyclic w r initial x ready go⟩
  · simp [auditAt,go]

theorem auditAt_saved {z} (hz : z ∈ support T) {u} (hu : z.2.1 = some u) :
    keep p w r.t r.rho = true ∧ z.1.1 = prepared p n hash w r ∧
    z.1.2 = restore p n hash initial u.1 ∧
    retain p n hash z.1.2 = some u.1 ∧
    Replay.Accepted p n hash x u.1 ∧ Passed (Privacy.scored p n hash x z.1) ∧
    (z.2.2 = 1 ∨ z.2.2 = 4) ∧
    (u.2 ≠ none → z.2.2 = 4 ∧ Replay.Fresh p n hash initial u.1.1) := by
  by_cases go : keep p w r.t r.rho = true
  · rw [auditAt,ite_eq_left go,support_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    obtain rfl : y.1 = u := Option.some.inj hu
    have mem : y.1.1 ∈ support (Replay.original p n hash initial P) := by
      rw [← support_eq_of_evalDistEq (Replay.capped_original p n hash initial P 3 3
        (Replay.three_budget p n hash cyclic w r)),support_map]
      exact ⟨y,hy,rfl⟩
    obtain ⟨reads,ret⟩ := restored_reads p n hash cyclic w r initial go mem
    rw [Replay.three_law,mem_support_bind_iff] at mem
    obtain ⟨v,_,eq⟩ := mem
    rw [support_pure,Set.mem_singleton_iff] at eq
    have accept : Replay.Accepted p n hash x y.1.1 := by
      rw [eq]
      exact Replay.respond_accepted p n hash cyclic w r x ready go v.1
    have verified := (Replay.score p n hash x y.1.1 (total (restore p n hash initial y.1.1).2)
      (fun i => total_extends _ _ _ (reads i))).mp accept
    obtain ⟨count,found⟩ := Bridge.count_support p n hash cyclic w r initial x ready go hy
    refine ⟨go,rfl,rfl,ret,accept,⟨Option.some_ne_none _,congrArg some verified⟩,count,?_⟩
    intro hs
    obtain ⟨four,clear⟩ := found (Option.isSome_iff_ne_none.mpr hs)
    refine ⟨four,?_⟩
    rw [eq,Replay.Fresh,Replay.respond_key]
    exact clear
  · rw [auditAt,ite_eq_right go,support_pure,Set.mem_singleton_iff] at hz
    subst z
    cases hu

theorem auditAt_support {z} (hz : z ∈ support T) :
    (z.2.2 = 0 ∧ z.2.1 = none ∧ z.1.2 = (none,initial)) ∨
    (Passed (Privacy.scored p n hash x z.1) ∧ (z.2.2 = 1 ∨ z.2.2 = 4)) := by
  by_cases go : keep p w r.t r.rho = true
  · have someSaved : ∃ u, z.2.1 = some u := by
      rw [auditAt,ite_eq_left go,support_map] at hz
      obtain ⟨y,_,rfl⟩ := hz
      exact ⟨_,rfl⟩
    obtain ⟨u,hu⟩ := someSaved
    obtain ⟨_,_,_,_,_,pass,count,_⟩ := auditAt_saved p n hash cyclic w initial x ready r hz hu
    exact .inr ⟨pass,count⟩
  · rw [auditAt,ite_eq_right go,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact .inl ⟨rfl,rfl,rfl⟩

end DeviceBinding.SharpVec.Honest.Online.Common

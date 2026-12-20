-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayTrial

/-! Agreement of the full trace with each native sibling on support. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
variable [DecidableEq Address] (σ : Table) (P : Prover) (q : ℕ)
local notation "V" => setting p d n hash
local notation "A" => augmented p d n hash P
local notation "R" => full p d n hash σ P q
local notation "T" => trial p d n hash σ P q

theorem supported {r} (mem : r ∈ support T) {s} (got : r.1.2 = some s) :
    Native p d n hash r.1.1.1 s := by
  rw [trial,support_map] at mem
  obtain ⟨u,hu,rfl⟩ := mem
  change u.1.2.map (fun t => siblings t.2) = some s at got
  cases h : u.1.2 with
  | none => simp [h] at got
  | some z =>
    obtain ⟨o,b⟩ := z
    rw [h, Option.map_some, Option.some.injEq] at got
    subst s
    have same := (Trace.same_original (V) slots (q+3) _ hu h).1
    change Native p d n hash u.1.1.1.1 _
    rw [same]
    refine native p d n hash o b ?_
    have ht : (some (o,b),u.2) ∈ support
        (FirstAccepting.extract (V) slots (q+3) (simulateQ (cacheFirst σ) A)) := by
      rw [← Trace.forget_law,support_map]
      exact ⟨u,hu,congrArg (fun x => (x,u.2)) h⟩
    rw [support_eq_of_evalDistEq (FirstAccepting.extract_evalDistEq (V) slots (q+3)
      (simulateQ (cacheFirst σ) A)), mem_support_bind_iff] at ht
    obtain ⟨F,hF,h⟩ := ht
    rw [support_map] at h
    obtain ⟨⟨t,k⟩,ht,h⟩ := h
    cases t with
    | none =>
      have hn : (none : Option (Decor × (∀ i, Proofs i))) = some (o,b) := congrArg Prod.fst h
      cases hn
    | some t =>
      have good := FirstAccepting.retained_compatPairs (V) slots (q+3)
        (simulateQ (cacheFirst σ) A) F hF ht
      have both : some (t.2.1.out,fun i => (V).proof i (t.2.2 i).2.out) = some (o,b) :=
        congrArg Prod.fst h
      have eq := Option.some.inj both
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact good.2.2

end DeviceBinding.SharpDate.Replay

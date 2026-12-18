-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrefixTape
import DeviceBinding.SharpReplayReadList

/-! The length counts prior lookups. The number of distinct addresses
controls the contact bound. The history is kept even on refusal. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace Lookups

variable [DecidableEq Address]

variable {Raw I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) (path : ListAt)
local notation "Init" => Prefix.scope r (fun _ => none)
local notation "Real" => AfterKey.realView draw reg (read path) r i
local notation "Sim" => AfterKey.publicView draw reg (read path) r
local notation "Runs" => AfterKey.runs draw reg (read path) r i
local notation "Prep" => prepare path

theorem supported (p : Parameters) {a} (ha : a ∈ support (read path p)) :
    List.Forall₂ (fun key w => a.2 key = some w) (path p) a.1 ∧
    (∀ n, CacheSize a.2 n ↔ (path p).toFinset.card ≤ n) ∧
    (∀ key, (a.2 key).isSome ↔ key ∈ path p) := by
  rw [read,support_eq_of_evalDistEq (fill_law (path p) _ _ le_rfl),support_map] at ha
  obtain ⟨ws,_,rfl⟩ := ha
  exact ⟨fill_consistent _ _ _,prepared_size_iff path ws p,prepared_occupied path ws p⟩

theorem history {z} (hz : z ∈ support Runs) :
    let p := z.2.1.parameters z.2.2.1
    List.Forall₂ (fun key w => z.1.2 key = some w) (path p) z.1.1 ∧
    (∀ n, CacheSize z.1.2 n ↔ (path p).toFinset.card ≤ n) ∧
    (∀ key, (z.1.2 key).isSome ↔ key ∈ path p) := by
  rw [AfterKey.runs,AfterKey.after,mem_support_bind_iff] at hz
  obtain ⟨u,_,hk⟩ := hz
  dsimp only at hk
  rw [mem_support_bind_iff] at hk
  obtain ⟨k,_,ha⟩ := hk
  rw [mem_support_bind_iff] at ha
  obtain ⟨a,prior,h⟩ := ha
  rw [support_map] at h
  obtain ⟨_,_,rfl⟩ := h
  exact supported path _ prior

variable (q m : ℕ) (bound : ∀ p, (path p).length ≤ q)
    (size : ∀ p, (path p).toFinset.card ≤ m)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
    (other : admitted reg (Prefix.scope r (fun _ => none)) j)
include bound size ok

theorem one_show : AfterKey.ShowLaw draw reg (read path) r i m :=
  AfterKey.one_show draw reg (read path) (tape q) Prep r i m (read_law path q bound)
    (fun ws _ _ p _ => (prepared_size_iff path ws p m).mpr (size p)) ok

include other
theorem combine {St : Type} (client : Client Raw St)
    (prover : Parameters → St → Replay.Nonce32 → Replay.Prover)
    (q₁ q₂ s : ℕ) (limit : Option ℕ)
    (budget : ∀ u, Sample.Budgets (reg u) (install r client prover) q₁ q₂ s) :
    AfterKey.Guarantees draw reg (read path) r i j m client prover q₁ q₂ s limit :=
  AfterKey.combine draw reg (read path) (tape q) Prep r i j m (read_law path q bound)
    (fun ws _ _ p _ => (prepared_size_iff path ws p m).mpr (size p)) ok other
    client prover q₁ q₂ s limit budget

end Lookups

end DeviceBinding.SharpDate.Profile

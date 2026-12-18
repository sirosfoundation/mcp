-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestStrategy
import DeviceBinding.SharpPrivacyRow
import DeviceBinding.SharpProfileSecurity

/-! A pre-nonce public client making one actual tagged DATE query
before asking for the same credential as Branch. The prior answer
remains in the real cache. The post-nonce prover receives only the
ordinary optional signing reply, public inputs, and its own fixed
holder data. The refusal fallback is exactly the original Branch one. -/

namespace DeviceBinding.SharpDate.Honest.Online.Warm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32)
local notation "A" => Privacy.Row.cell b hash m
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request

def rules : Profile.Rules := ⟨fun _ => D,hash⟩

def ask : Client ℕ Branch.St := fun p => do
  let _ ← liftM ((Spec ℕ).query (.inl (.inr A)))
  Branch.ask b p

local notation "C" => ask b hash m

theorem limits (p : Parameters) :
    IsQueryBoundP (C p) (· matches .inl (.inr _)) 1 ∧
    IsQueryBoundP (C p) (fun u => u.isRight = true) 1 ∧
    IsQueryBoundP (C p) (fun _ => True) 2 := by
  simp [ask,Branch.ask,oneRequest,isQueryBoundP_query_bind_iff]

variable (t : Tape D) (fallback : Packet)

def strategy : Keyed.Sample.Strategy ℕ Branch.St Replay.Nonce32 :=
  Profile.install (rules hash) C (Branch.prover b hash t fallback)

theorem budgets : Keyed.Sample.Budgets (R) (strategy b hash m t fallback) 1 3 1 :=
  ⟨fun _ _ => Replay.nonce_inj,fun p _ => (limits b hash m p).1,
    (Branch.budgets b hash t fallback).3,fun p _ => (limits b hash m p).2.1⟩

variable [DecidableEq Address]
local notation "T" => Privacy.Row.initial b hash m

theorem fresh :
    (roStep A).run (fun _ => none) = (do
      let word ← $ᵗ FieldWord
      pure (word,T word)) := by
  rw [PSDate.Config.fresh_step _ _ rfl]
  refine bind_congr fun word => ?_
  have eq : Function.update (fun _ => none) A (some word) = T word := by
    funext j
    by_cases h : j = A
    · rw [h,Privacy.Row.present,Function.update_self]
    · rw [Function.update_of_ne h]
      exact (ite_eq_right h).symm
  rw [eq]

variable (p : Parameters) (x : BLSScalar) (policy : Policy ℕ)
local notation "I" => issue p x policy 1 b.g

theorem attempts_law :
    attempts p x policy C = (do
      let word ← $ᵗ FieldWord
      let e ← $ᵗ BLSScalar
      pure (reply p x policy ((b.g,1),e),T word,[((b.g,1),e)])) := by
  simp only [attempts,ask,Branch.ask,oneRequest,simulateQ_bind,simulateQ_spec_query,
    phase,roImpl,publicStep,StateT.run]
  change ((roStep A).run (fun _ => none) >>= _) >>= _ = _
  rw [fresh]
  simp only [bind_assoc,pure_bind]
  rfl

theorem start_law :
    start p x policy C = (do
      let word ← $ᵗ FieldWord
      let e ← $ᵗ BLSScalar
      let a := I e
      pure (a.map Entry.reply,T word,a.toList)) := by
  rw [start,attempts_law]
  simp only [map_bind,map_pure]
  refine bind_congr fun word => bind_congr fun e => ?_
  cases h : I e <;> simp [reply,successful,entry,h]

end DeviceBinding.SharpDate.Honest.Online.Warm

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecIssue
import Socket.Proofs.S3.Cache

/-! A pre-nonce signing interface for the typed vector extension.
Every request, including a refusal, consumes one independent exponent.
The private ledger records all attempts in chronological order. Only
successful records enter the log. The client receives the signing reply
and has ordinary access to the shared logical oracle. It is not given
the signing key, the private draws, the ledger or the cache. -/

namespace DeviceBinding.SharpVec.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec

abbrev Ask (L : ℕ) (Raw : Type) := BlsG1 × (Fin L → Raw)
abbrev Send (L : ℕ) (Raw : Type) := (Ask L Raw →ₒ Option Signature)
abbrev Spec (L N D : ℕ) (Raw : Type) := (unifSpec + (Address L N D →ₒ FieldWord)) + Send L Raw
abbrev SignerSpec (L : ℕ) (Raw : Type) := unifSpec + Send L Raw
abbrev Client (L N D : ℕ) (Raw St : Type) := Config L N D → OracleComp (Spec L N D Raw) St
abbrev Log (L : ℕ) (Raw : Type) := List (Entry L Raw)
abbrev Attempt (L : ℕ) (Raw : Type) := Ask L Raw × BLSScalar
abbrev Ledger (L : ℕ) (Raw : Type) := List (Attempt L Raw)

variable {L N D : ℕ} {Raw St : Type} (p : Config L N D) (x : BLSScalar) (policy : Policy L Raw)

def entry (a : Attempt L Raw) : Option (Entry L Raw) :=
  issue p x policy a.1.2 a.1.1 a.2

def reply (a : Attempt L Raw) : Option Signature :=
  (entry p x policy a).map Entry.reply

def successful (calls : Ledger L Raw) : Log L Raw :=
  calls.filterMap (entry p x policy)

def inputs (log : Log L Raw) : List (Input L) := log.map Entry.input

def publicStep (ask : Ask L Raw) (calls : Ledger L Raw) :
    ProbComp (Option Signature × Ledger L Raw) := do
  let e ← $ᵗ BLSScalar
  pure (reply p x policy (ask,e), calls ++ [(ask,e)])

def signer : QueryImpl (SignerSpec L Raw) (StateT (Ledger L Raw) ProbComp) :=
  fun i => match i with
    | .inl n => StateT.lift (liftM (unifSpec.query n))
    | .inr ask => publicStep p x policy ask

/-- Raw calls are made to one fixed issuer. Its policy may check the
requested holder point. No knowledge of that point's scalar is inferred
from policy acceptance. -/
theorem logged {calls : Ledger L Raw} {a : Entry L Raw}
    (mem : a ∈ successful p x policy calls) :
    Logged p x policy a.raw a.input.1 a ∧
    ((a.input.1,a.raw),a.reply.2) ∈ calls := by
  obtain ⟨⟨⟨pk,m⟩,e⟩,hm,ha⟩ := List.mem_filterMap.mp mem
  obtain ⟨ex,ok⟩ := exact_entry p x policy m pk e ha
  have raw := ok.2.2.1
  have key := ok.2.2.2.2.2.1
  rw [ex,raw,key]
  exact ⟨ok,hm⟩

theorem appended (calls : Ledger L Raw) (a : Attempt L Raw) :
    successful p x policy (calls ++ [a]) =
      successful p x policy calls ++ (entry p x policy a).toList := by
  simp only [successful,List.filterMap_append]
  cases h : entry p x policy a <;> simp [h]

theorem signed_pairs (calls : Ledger L Raw) :
    inputs (successful p x policy calls) =
      calls.filterMap (fun a => (entry p x policy a).map Entry.input) := by
  simp [inputs,successful,List.map_filterMap]

variable [DecidableEq (Address L N D)]

def phase : QueryImpl (Spec L N D Raw) (StateT (Table L N D × Ledger L Raw) ProbComp) :=
  fun i => match i with
    | .inl t => fun ⟨σ,calls⟩ => do
        let z ← (roImpl t).run σ
        pure (z.1,z.2,calls)
    | .inr a => fun ⟨σ,calls⟩ => do
        let z ← publicStep p x policy a calls
        pure (z.1,σ,z.2)

variable (client : Client L N D Raw St)

def attempts : ProbComp (St × Table L N D × Ledger L Raw) :=
  (simulateQ (phase p x policy) (client p)).run ((fun _ => none),[])

def start : ProbComp (St × Table L N D × Log L Raw) :=
  (fun z => (z.1,z.2.1,successful p x policy z.2.2)) <$> attempts p x policy client

theorem start_logged {z : St × Table L N D × Log L Raw}
    (hz : z ∈ support (start p x policy client)) :
    ∀ a ∈ z.2.2, Logged p x policy a.raw a.input.1 a := by
  rw [start,support_map] at hz
  obtain ⟨_,_,rfl⟩ := hz
  exact fun a ha => (logged p x policy ha).1

end DeviceBinding.SharpVec.Honest.Online

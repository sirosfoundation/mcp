-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestIssue
import Socket.Proofs.S3.Cache

/-! A pre-nonce signing interface for the one-coordinate extension.
Every request, including a refusal, consumes one independent exponent.
The private ledger records all attempts in chronological order. Only
successful records enter the log. The client receives the signing reply
and has ordinary access to the shared logical oracle. It is not given
the signing key, the private draws, the ledger or the cache. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec

abbrev Ask (Raw : Type) := BlsG1 × Raw
abbrev Send (Raw : Type) := (Ask Raw →ₒ Option Signature)
abbrev Spec (Raw : Type) := (unifSpec + (Address →ₒ FieldWord)) + Send Raw
abbrev SignerSpec (Raw : Type) := unifSpec + Send Raw
abbrev Client (Raw St : Type) := Parameters → OracleComp (Spec Raw) St
abbrev Log (Raw : Type) := List (Entry Raw)
abbrev Attempt (Raw : Type) := Ask Raw × BLSScalar
abbrev Ledger (Raw : Type) := List (Attempt Raw)

variable {Raw St : Type} (p : Parameters) (x : BLSScalar) (policy : Policy Raw)

def entry (a : Attempt Raw) : Option (Entry Raw) :=
  issue p x policy a.1.2 a.1.1 a.2

def reply (a : Attempt Raw) : Option Signature :=
  (entry p x policy a).map Entry.reply

def successful (calls : Ledger Raw) : Log Raw :=
  calls.filterMap (entry p x policy)

def inputs (log : Log Raw) : List Input := log.map Entry.input

def publicStep (ask : Ask Raw) (calls : Ledger Raw) :
    ProbComp (Option Signature × Ledger Raw) := do
  let e ← $ᵗ BLSScalar
  pure (reply p x policy (ask,e), calls ++ [(ask,e)])

def signer : QueryImpl (SignerSpec Raw) (StateT (Ledger Raw) ProbComp) :=
  fun i => match i with
    | .inl n => StateT.lift (liftM (unifSpec.query n))
    | .inr ask => publicStep p x policy ask

/-- Raw calls are made to one fixed issuer. Its policy may check the
requested holder point. No knowledge of that point's scalar is inferred
from policy acceptance. -/
theorem logged {calls : Ledger Raw} {a : Entry Raw}
    (mem : a ∈ successful p x policy calls) :
    Logged p x policy a.raw a.input.1 a ∧
    ((a.input.1,a.raw),a.reply.2) ∈ calls := by
  obtain ⟨⟨⟨pk,m⟩,e⟩,hm,ha⟩ := List.mem_filterMap.mp mem
  obtain ⟨ex,ok⟩ := exact_entry p x policy m pk e ha
  have raw := ok.2.2.1
  have key := ok.2.2.2.2.2.1
  rw [ex,raw,key]
  exact ⟨ok,hm⟩

theorem appended (calls : Ledger Raw) (a : Attempt Raw) :
    successful p x policy (calls ++ [a]) =
      successful p x policy calls ++ (entry p x policy a).toList := by
  simp only [successful,List.filterMap_append]
  cases h : entry p x policy a <;> simp [h]

theorem signed_pairs (calls : Ledger Raw) :
    inputs (successful p x policy calls) =
      calls.filterMap (fun a => (entry p x policy a).map Entry.input) := by
  simp [inputs,successful,List.map_filterMap]

variable [DecidableEq Address]

def phase : QueryImpl (Spec Raw) (StateT (Table × Ledger Raw) ProbComp) :=
  fun i => match i with
    | .inl t => fun ⟨σ,calls⟩ => do
        let z ← (roImpl t).run σ
        pure (z.1,z.2,calls)
    | .inr a => fun ⟨σ,calls⟩ => do
        let z ← publicStep p x policy a calls
        pure (z.1,σ,z.2)

variable (client : Client Raw St)

def attempts : ProbComp (St × Table × Ledger Raw) :=
  (simulateQ (phase p x policy) (client p)).run ((fun _ => none),[])

def start : ProbComp (St × Table × Log Raw) :=
  (fun z => (z.1,z.2.1,successful p x policy z.2.2)) <$> attempts p x policy client

theorem start_logged {z : St × Table × Log Raw}
    (hz : z ∈ support (start p x policy client)) :
    ∀ a ∈ z.2.2, Logged p x policy a.raw a.input.1 a := by
  rw [start,support_map] at hz
  obtain ⟨_,_,rfl⟩ := hz
  exact fun a ha => (logged p x policy ha).1

end DeviceBinding.SharpDate.Honest.Online

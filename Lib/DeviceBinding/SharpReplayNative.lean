-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateWallet

/-! The three actual verifier queries, their replies and the native pairs
needed for the conditional BBS# and DATE readers. Issuer information
enters only the final scoring function. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Words := Fin 3 → FieldWord
abbrev Decor := Packet × Words

structure Siblings where
  holder : HolderProof BLSScalar
  validity : Proof BLSScalar
  date : DateProof

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)

def key (o : Packet) : Fin 3 → Address :=
  let f := front p d n hash o.points
  Fin.cases (.holder f (holderFirst f.statement o.holder))
    (Fin.cases (.validity f (firstMessage f.statement o.validity))
      (fun _ => .date (readKey d p.pg f.dateView o.date)))

theorem key_injective (o : Packet) : Function.Injective (key p d n hash o) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

/-- Only the three entries read by this packet are used for scoring.
This total extension makes no assertion about the remaining cache. -/
def oracle (z : Decor) : Address → FieldWord
  | .holder _ _ => z.2 0
  | .validity _ _ => z.2 1
  | .date _ => z.2 2

theorem oracle_key (z : Decor) (i : Fin 3) :
    oracle z (key p d n hash z.1 i) = z.2 i := by
  fin_cases i <;> rfl

def Accepted (x : BLSScalar) (z : Decor) : Prop :=
  verify p d n hash (oracle z) x z.1 = true

theorem score (x : BLSScalar) (z : Decor) (H : Address → FieldWord)
    (read : ∀ i, H (key p d n hash z.1 i) = z.2 i) :
    Accepted p d n hash x z ↔ verify p d n hash H x z.1 = true := by
  have a := read 0
  have b := read 1
  have c := read 2
  let f := front p d n hash z.1.points
  change H (.holder f (holderFirst f.statement z.1.holder)) = z.2 0 at a
  change H (.validity f (firstMessage f.statement z.1.validity)) = z.2 1 at b
  change H (.date (readKey d p.pg f.dateView z.1.date)) = z.2 2 at c
  unfold Accepted verify verifyDate
  simp only [Function.comp_apply]
  rw [a,b,c]
  rfl

structure Native (o : Packet) (s : Siblings) : Prop where
  validity :
    (compact (front p d n hash o.points).statement).TranscriptPair
      (front p d n hash o.points).statement o.validity s.validity
  holder :
    (holderCompact (front p d n hash o.points).statement).TranscriptPair
      (front p d n hash o.points).statement o.holder s.holder
  datePair :
    (d.fs p.pg).TranscriptPair (front p d n hash o.points).dateView o.date s.date

def Found (z : Decor) (r : Option Siblings) : Prop :=
  ∃ s, r = some s ∧ Native p d n hash z.1 s

end DeviceBinding.SharpDate.Replay

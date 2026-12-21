-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixController

/-! A user is registered independently of the records later requested. A slot
has one fixed owner. Secret draws, successful slots, credit and the response
buffer stay inside the service. Only a complete batch can reach the observer. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Bundle (n : ℕ) := List (Fin n × Signature)

inductive Command (L N D n h : ℕ) (Raw : Type) where
  | register (u : Fin h)
  | reserve (i : Fin n) (m : Fin L → Raw)
  | issue (a : Honest.Online.Ask L Raw)
  | lookup (a : Hash L N D)
  | display (i : Fin n) (q : PluginNonce)
  | corrupt (u : Fin h)
  | skip

inductive Reply (L N D k n : ℕ) where
  | point (pk : BlsG1)
  | registered (ok : Bool)
  | issued (s : Option Signature)
  | value (w : FieldWord)
  | shown (d : Option (Option (Out L N D k) × Option Bool))
  | opened (h : BLSScalar) (rs : Bundle n)
  | unavailable
  | skipped

structure Action (L N D k n h : ℕ) (Raw S : Type) where
  choose : S → ProbComp (Command L N D n h Raw × S)
  hear : S → Reply L N D k n → S

structure Schedule (L N D k n h : ℕ) (Raw S : Type) where
  owner : Fin n → Fin h
  actions : List (Action L N D k n h Raw S)
  first : S
  cap : Port.Caps

structure Accounts (n h : ℕ) where
  keys : Fin h → Option BLSScalarˣ
  enrolled : Fin n → Bool
  released : Fin h → Option (Bundle n)
  credit : ℕ

inductive Job (n h : ℕ) where
  | idle
  | forward
  | publish (pk : BlsG1)
  | enrolling (i : Fin n)
  | batch (u : Fin h) (x : BLSScalarˣ) (left : List (Fin n)) (got : Bundle n)
  | cached (x : BLSScalarˣ) (rs : Bundle n)
  | deny

structure Memory (n h : ℕ) (S : Type) where
  publicState : S
  accounts : Accounts n h
  job : Job n h

variable {n h : ℕ} {S : Type}
def initial (s : S) (c : ℕ) : Memory n h S :=
  ⟨s,⟨fun _ => none,fun _ => false,fun _ => none,c⟩,.idle⟩

def roster (owner : Fin n → Fin h) (b : Accounts n h) (u : Fin h) :=
  (List.finRange n).filter fun i => owner i == u && b.enrolled i

theorem mem_roster (owner : Fin n → Fin h) (b : Accounts n h) (u : Fin h) (i : Fin n) :
    i ∈ roster owner b u ↔ owner i = u ∧ b.enrolled i = true := by
  simp [roster]

theorem once (owner : Fin n → Fin h) (b : Accounts n h) (u : Fin h) :
    (roster owner b u).Nodup ∧ (roster owner b u).length ≤ n :=
  ⟨(List.nodup_finRange n).filter _, by simpa [roster] using
    (List.length_filter_le (fun i : Fin n => owner i == u && b.enrolled i) (List.finRange n))⟩

/-- Credit counts credentials. A request over budget releases nothing.
A previously opened holder gets the complete cached reply even at zero credit. -/
def startBatch (owner : Fin n → Fin h) (b : Accounts n h) (u : Fin h) : Job n h :=
  match b.keys u with
  | none => .deny
  | some x =>
    match b.released u with
    | some rs => .cached x rs
    | none =>
      let is := roster owner b u
      if is.length ≤ b.credit then .batch u x is [] else .deny

def nextSlot : Job n h → Option (Fin n)
  | .batch _ _ (i :: _) _ => some i
  | _ => none

def acceptOne (j : Job n h) (s : Signature) : Job n h :=
  match j with
  | .batch u x (i :: is) got => .batch u x is ((i,s) :: got)
  | _ => j

def settle (b : Accounts n h) (u : Fin h) (rs : Bundle n) : Accounts n h :=
  { b with released := Function.update b.released u (some rs), credit := b.credit - rs.length }

def available (b : Accounts n h) (u : Fin h) : Option BLSScalarˣ :=
  if (b.released u).isSome then none else b.keys u

end DeviceBinding.SharpVec.WithPm.Mixed.Group

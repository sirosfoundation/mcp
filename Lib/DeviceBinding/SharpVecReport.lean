-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecFrame
import DeviceBinding.SharpVecReplayTrial
import DeviceBinding.SharpVecIssue

namespace DeviceBinding.SharpVec.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest
variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)

abbrev Opening := BLSScalar × BLSScalar

inductive Report (L N : ℕ)
  | credential (w : Honest.Credential L) (rho : Fin N → BLSScalar)
  | exceptional (e : Evidence BLSScalar L)
  | relation (e : Opening)

def PedTest (e : Opening) : Prop :=
  e.1 ≠ 0 ∧ e.1 • p.bases.pg.Y0 + e.2 • p.bases.pg.Y1 = 0

def subject (w : Honest.Credential L) : Input L :=
  (w.holder • p.bases.holderBase, w.value)

variable (o : Packet L N D) (s : Siblings L N)
local notation "F" => front p n hash o.points o.disclosed
local notation "W" => read o.validity s.validity

def recovered : Honest.Credential L :=
  let v := vector (F).statement o.validity s.validity o.holder s.holder
  ⟨v.witness.tag, v.witness.exponent, v.witness.holder, v.values⟩

def compareOpenings (w : Honest.Credential L) (rho : Fin N → BLSScalar) (z : Opening) :
    Report L N :=
  let left := (Honest.selected p w.value,rho p.date.position)
  if left = z then .credential w rho else .relation (left.1 - z.1,left.2 - z.2)

def report : Report L N :=
  match core p n hash o s with
  | .inr e => .exceptional e
  | .inl _ =>
    match p.date.extract p.bases.pg (F).dateView o.date s.date with
    | .inr e => .relation e
    | .inl (ops,_) =>
      compareOpenings p (recovered p n hash o s) W.2.2.2.2.2 (ops.headD (0,0))

def submit (r : Replay.Saved L N D) : Option (Report L N) :=
  r.2.map (report p n hash r.1.1)

variable {Raw : Type} (x : BLSScalar) (log : List (Entry L Raw))

def FreshPair (w : Honest.Credential L) : Prop :=
  Issued p.bases w x ∧ subject p w ∉ log.map Entry.input

def Wins : Option (Report L N) → Prop
  | none => False
  | some (.exceptional e) => p.bases.tests p.issuer e
  | some (.relation e) => PedTest p e
  | some (.credential w _) => FreshPair p x log w

/-- All commitments, disclosures and the real returned DATE witness.
The holder scalar is kept in the authenticator, never in the signing log. -/
structure Valid (w : Honest.Credential L) (rho : Fin N → BLSScalar) : Prop where
  actual : w = recovered p n hash o s
  blinding : rho = W.2.2.2.2.2
  signed : Issued p.bases w x
  visible : w.value ∘ p.layout.rev = o.disclosed
  opens : commits p.bases p.layout w.value rho = o.points.commitments
  date : p.date.extract p.bases.pg (F).dateView o.date s.date =
    .inl ([(Honest.selected p w.value,rho p.date.position)],
      ((Honest.selected p w.value).val,rho p.date.position))
  lower : p.date.lo ≤ (Honest.selected p w.value).val
  upper : (Honest.selected p w.value).val ≤ p.date.hi

def Checked : Report L N → Prop
  | .exceptional e => p.bases.tests p.issuer e
  | .relation e => PedTest p e
  | .credential w rho => Valid p n hash o s x w rho

end DeviceBinding.SharpVec.Keyed

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpKeyedReport
import DeviceBinding.SharpReplayTrial
import DeviceBinding.SharpHonestOnline

/-! Attribution is scored by the challenger on a single successful row.
The report program knows neither the issuer exponent nor the retained log.
Freshness is of the pair (unblinded holder point, encoded value), even for
a recovered point outside the issuer's policy. Freshness of a combined group
element alone would define a different game. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest

variable {Raw : Type} (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)

def submit (r : Replay.Saved) : Option Report :=
  r.2.map (report p d n hash r.1.1)

def subject (w : Credential) : Input :=
  (w.holder • p.holderBase, w.value)

variable (x : BLSScalar) (policy : Policy Raw) (log : Online.Log Raw)

/-- The credential supplies the holder scalar. The predicate does not
test equality with an earlier signature, nor does it test enrollment
by a name external to the holder point. -/
def FreshPair (w : Credential) : Prop :=
  Issued p w x ∧ subject p w ∉ Online.inputs log

/-- None is never a winning report. Scoring needs no packet, DATE
witness, or forks beyond what the submitting program actually returns. -/
def Wins : Option Report → Prop
  | none => False
  | some (.exceptional e) => (profile p).tests p.issuer e
  | some (.relation e) => PedTest p e
  | some (.credential w _) => FreshPair p x log w

def selectRow (w : Credential) : Option (Entry Raw) :=
  HolderScan.scan (fun a => a.input.1) (fun a => a.input.2) id log
    (subject p w).1 (subject p w).2

theorem absent (w : Credential) :
    selectRow p log w = none ↔ subject p w ∉ Online.inputs log := by
  unfold selectRow
  rw [HolderScan.scan_none]
  rfl

/-- The selected row is the original entry, including policy, raw input,
actual response and domain. Noninjective encodings need no canonical inverse. -/
structure Record (w : Credential) (a : Entry Raw) : Prop where
  chosen : selectRow p log w = some a
  member : a ∈ log
  key : a.input = subject p w
  exact : Logged p x policy a.raw (subject p w).1 a
  encoding : policy.encode a.raw = some w.value

theorem selectRow_sound (logged : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    (w : Credential) {a : Entry Raw} (eq : selectRow p log w = some a) :
    Record p x policy log w a := by
  unfold selectRow at eq
  obtain ⟨mem,point,value⟩ := HolderScan.scan_some (fun a : Entry Raw => a.input.1)
    (fun a => a.input.2) id log (subject p w).1 (subject p w).2 eq
  have combined : a.input = subject p w := Prod.ext point value
  have facts := logged a mem
  have exact := facts
  rw [combined] at exact
  exact ⟨eq,mem,combined,exact,facts.2.2.2.2.2.2.1.trans (congrArg some value)⟩

/-- Existence of an actual row for an original packet. This does not
require the certificate to be obtainable from just the packet. -/
def Supported (o : Packet) : Prop :=
  ∃ (w : Credential) (rho : BLSScalar) (a : Entry Raw),
    Issued p w x ∧ Record p x policy log w a ∧
    Opens p.pg o.points.commitment (w.value,rho) ∧ d.lo ≤ w.value.val ∧ w.value.val ≤ d.hi

def Delivered (r : Replay.Saved) : Prop :=
  ∃ s w rho a, r.2 = some s ∧ Replay.Native p d n hash r.1.1 s ∧
    submit p d n hash r = some (.credential w rho) ∧
    Valid p d n hash r.1.1 s x w rho ∧ Record p x policy log w a

theorem supports (r : Replay.Saved) (h : Delivered p d n hash x policy log r) :
    Supported p d x policy log r.1.1 := by
  obtain ⟨_,w,rho,a,_,_,_,v,row⟩ := h
  exact ⟨w,rho,a,v.signed,row,v.opens,v.lower,v.upper⟩

/-- A deterministic partition on the actual run. The signed pair is
checked even when the enrollment procedure would have refused that pair. -/
theorem classify (nonzero : p.pg.Y1 ≠ 0)
    (logged : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a) (r : Replay.Saved)
    (accepted : Replay.Accepted p d n hash x r.1)
    (found : Replay.Found p d n hash r.1 r.2) :
    Delivered p d n hash x policy log r ∨ Wins p x log (submit p d n hash r) := by
  obtain ⟨s,hs,native⟩ := found
  have checked := report_checked p d n hash r.1.1 s x r.1.2 accepted native nonzero
  have submit_eq : submit p d n hash r = some (report p d n hash r.1.1 s) := by
    unfold submit
    rw [hs]
    rfl
  cases h : report p d n hash r.1.1 s with
  | exceptional e =>
    rw [h] at checked submit_eq
    rw [submit_eq]
    exact .inr checked
  | relation e =>
    rw [h] at checked submit_eq
    rw [submit_eq]
    exact .inr checked
  | credential w rho =>
    rw [h] at checked submit_eq
    change Valid p d n hash r.1.1 s x w rho at checked
    cases row : selectRow p log w with
    | none =>
      rw [submit_eq]
      exact .inr ⟨checked.signed,(absent p log w).mp row⟩
    | some a =>
      exact .inl ⟨s,w,rho,a,hs,native,submit_eq,checked,
        selectRow_sound p x policy log logged w row⟩

end DeviceBinding.SharpDate.Keyed

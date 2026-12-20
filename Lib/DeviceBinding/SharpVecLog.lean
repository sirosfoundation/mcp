-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecChecked

namespace DeviceBinding.SharpVec.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest
variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
variable {Raw : Type} (x : BLSScalar) (policy : Policy L Raw) (log : List (Entry L Raw))

def selectRow (w : Honest.Credential L) : Option (Entry L Raw) :=
  Credential.HolderScan.scan (fun a => a.input.1) (fun a => a.input.2) id log
    (subject p w).1 (subject p w).2

theorem absent (w : Honest.Credential L) :
    selectRow p log w = none ↔ subject p w ∉ log.map Entry.input := by
  unfold selectRow
  rw [Credential.HolderScan.scan_none]
  rfl

structure Record (w : Honest.Credential L) (a : Entry L Raw) : Prop where
  chosen : selectRow p log w = some a
  member : a ∈ log
  key : a.input = subject p w
  exact : Logged p x policy a.raw a.input.1 a
  encoding : policy.encode ∘ a.raw = w.value

theorem selectRow_sound (logged : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    (w : Honest.Credential L) {a : Entry L Raw} (eq : selectRow p log w = some a) :
    Record p x policy log w a := by
  obtain ⟨mem,point,value⟩ := Credential.HolderScan.scan_some (fun a : Entry L Raw => a.input.1)
    (fun a => a.input.2) id log (subject p w).1 (subject p w).2 eq
  have facts := logged a mem
  exact ⟨eq,mem,Prod.ext point value,facts,(row p x policy _ _ _ facts).2.symm.trans value⟩

def Supported (o : Packet L N D) : Prop :=
  ∃ (w : Honest.Credential L) (rho : Fin N → BLSScalar) (a : Entry L Raw),
    Issued p.bases w x ∧ Record p x policy log w a ∧
    w.value ∘ p.layout.rev = o.disclosed ∧
    commits p.bases p.layout w.value rho = o.points.commitments ∧
    p.date.lo ≤ (Honest.selected p w.value).val ∧ (Honest.selected p w.value).val ≤ p.date.hi

def Delivered (r : Replay.Saved L N D) : Prop :=
  ∃ s w rho a, r.2 = some s ∧ Native p n hash r.1.1 s ∧
    submit p n hash r = some (.credential w rho) ∧
    Valid p n hash r.1.1 s x w rho ∧ Record p x policy log w a

variable (r : Replay.Saved L N D)

theorem supports (h : Delivered p n hash x policy log r) :
    Supported p x policy log r.1.1 := by
  obtain ⟨_,w,rho,a,_,_,_,v,row⟩ := h
  exact ⟨w,rho,a,v.signed,row,v.visible,v.opens,v.lower,v.upper⟩

/-- The selected row matches both the holder point and the complete vector,
including hidden positions unused by any predicate. The exceptional
reports are scored even for recovered inputs outside the enrollment policy. -/
theorem classify (nonzero : p.bases.pg.Y1 ≠ 0)
    (logged : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    (accepted : Replay.Accepted p n hash x r.1)
    (found : Replay.Found p n hash r.1 r.2) :
    Delivered p n hash x policy log r ∨ Wins p x log (submit p n hash r) := by
  obtain ⟨s,hs,native⟩ := found
  have checked := report_checked p n hash r.1.1 s x r.1.2 accepted native nonzero
  have submit_eq : submit p n hash r = some (report p n hash r.1.1 s) := by
    unfold submit
    rw [hs]
    rfl
  cases h : report p n hash r.1.1 s with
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
    change Valid p n hash r.1.1 s x w rho at checked
    cases row : selectRow p log w with
    | none =>
      rw [submit_eq]
      exact .inr ⟨checked.signed,(absent p log w).mp row⟩
    | some a =>
      exact .inl ⟨s,w,rho,a,hs,native,submit_eq,checked,
        selectRow_sound p x policy log logged w row⟩

end DeviceBinding.SharpVec.Keyed

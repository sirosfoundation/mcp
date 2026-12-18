-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpKeyedExplains

/-! Which successful row does a saved replay explain?
The checker keeps the exact record, including the original raw input and
issuer reply. The reader runs on the same packet and siblings throughout.
In particular two successful rows can have the same encoded DATE value. -/

namespace DeviceBinding.SharpDate.Keyed.Selection
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
open Honest
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (x : BLSScalar) (policy : Policy Raw)

/-- No earlier row may match both fields. Later entries are unrestricted. -/
theorem select (a : Entry Raw) (w : Credential) (left right : Online.Log Raw)
    (key : a.input = subject p w) (fresh : a.input ∉ Online.inputs left) :
    selectRow p (left ++ a :: right) w = some a := by
  have skip : selectRow p left w = none := (absent p left w).mpr (key ▸ fresh)
  unfold selectRow HolderScan.scan at skip ⊢
  rw [List.find?_append, skip]
  simp [key]

theorem record (a : Entry Raw) (w : Credential) (left right : Online.Log Raw)
    (fresh : a.input ∉ Online.inputs left) (row : Record p x policy [a] w a) :
    Record p x policy (left ++ a :: right) w a :=
  ⟨select p a w left right row.key fresh,
    List.mem_append.mpr (Or.inr (List.mem_cons_self ..)),row.key,row.exact,row.encoding⟩

/-- This is a score on the retained execution. It does not give the log
or the selected row to the public submission algorithm. -/
def AtRow (log : Online.Log Raw) (r : Replay.Saved) (a : Entry Raw) : Prop :=
  Framed p d n hash x policy log r ∧
  ∃ w rho, submit p d n hash r = some (.credential w rho) ∧ Record p x policy log w a

/-- Uniqueness of the row selected by this deterministic scan for this
report. The log may contain duplicate credentials or additional signatures. -/
theorem unique (log : Online.Log Raw) (r : Replay.Saved) (a b : Entry Raw)
    (ha : AtRow p d n hash x policy log r a)
    (hb : AtRow p d n hash x policy log r b) : a = b := by
  obtain ⟨w,ρ,ta,ra⟩ := ha.2
  obtain ⟨u,η,tb,rb⟩ := hb.2
  have same := Option.some.inj (ta.symm.trans tb)
  cases same
  exact Option.some.inj (ra.chosen.symm.trans rb.chosen)

theorem extend (a : Entry Raw) (left right : Online.Log Raw) (r : Replay.Saved)
    (fresh : a.input ∉ Online.inputs left)
    (single : Framed p d n hash x policy [a] r) :
    AtRow p d n hash x policy (left ++ a :: right) r a := by
  obtain ⟨s,w,ρ,b,v,h,native,got,valid,row,rest⟩ := single
  have eq : b = a := List.mem_singleton.mp row.member
  subst b
  have now := record p x policy a w left right fresh row
  exact ⟨⟨s,w,ρ,a,v,h,native,got,valid,now,rest⟩,w,ρ,got,now⟩

/-- Both requests can carry the very same value. The holder point
distinguishes the selected row even if it is second in the log. -/
theorem pair (a b : Entry Raw) (side : Bool) (r : Replay.Saved)
    (distinct : a.input.1 ≠ b.input.1)
    (single : Framed p d n hash x policy [if side then b else a] r) :
    AtRow p d n hash x policy [a,b] r (if side then b else a) := by
  cases side with
  | false =>
    exact extend p d n hash x policy a [] [b] r (by simp [Online.inputs]) single
  | true =>
    have ne : b.input ≠ a.input := fun e => distinct (congrArg Prod.fst e.symm)
    exact extend p d n hash x policy b [a] [] r (by simp [Online.inputs,ne]) single

end DeviceBinding.SharpDate.Keyed.Selection

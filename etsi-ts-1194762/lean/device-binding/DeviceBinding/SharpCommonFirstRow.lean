-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonPair
import DeviceBinding.SharpCommonDuplicate

/-! The scan compares the entire signed pair. It chooses the second
row only when the second credential is used and its holder point or
encoded value differs. Signing randomness plays no role in this choice. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type}

def firstRow (a b : Entry Raw) (side : Bool) : Entry Raw :=
  if side then (if a.input = b.input then a else b) else a

theorem firstRow_key (a b : Entry Raw) (side : Bool) :
    (firstRow a b side).input = (if side then b else a).input := by
  cases side
  · rfl
  · by_cases eq : a.input = b.input <;> simp [firstRow,eq]

theorem firstRow_selected (a b : Entry Raw) (side : Bool) (diff : a.input ≠ b.input) :
    firstRow a b side = (if side then b else a) := by
  simp [firstRow,diff]

variable (p : Parameters) (d : Request) (x : BLSScalar) (policy : Policy Raw)
    (i j : Holder Raw) (a b : Entry Raw) (side : Bool)
    (left : AlignedRow p d x policy i a) (right : AlignedRow p d x policy j b)
    (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1)) [DecidableEq Address]
local notation "W" => choose (signedRow i a) (signedRow j b) side
include left right

theorem audit_first {z} (hz : z ∈ support (audited p d n hash cyclic W)) {u}
    (hu : z.2.1 = some u) (good : u.2 ≠ none) :
    Keyed.Selection.AtRow p d n hash x policy [a,b] u (firstRow a b side) ∧
    ∃ rho, Keyed.submit p d n hash u = some (.credential W rho) := by
  by_cases eq : a.input = b.input
  · have row : firstRow a b side = a := by simp [firstRow,eq]
    rw [row]
    exact (audit_duplicate p d x policy i j a b side left right n hash cyclic eq hz hu good).2.2.2
  rw [firstRow_selected a b side eq]
  have src := aligned_choice p d x policy i j a b side left right
  have hw : W = signedRow (if side then j else i) (if side then b else a) := by cases side <;> rfl
  have ready : Ready p d W x := hw.symm ▸ src.valid
  have key := (congrArg (Keyed.subject p) hw).trans src.key
  obtain ⟨single,got⟩ :=
    audited_exact p d n hash cyclic W x ready policy (if side then b else a) src.logged key hz hu good
  refine ⟨?_,got⟩
  cases side
  · exact Keyed.Selection.extend p d n hash x policy a [] [b] u (by simp [inputs]) single
  · exact Keyed.Selection.extend p d n hash x policy b [a] [] u (by simp [inputs,Ne.symm eq]) single

end DeviceBinding.SharpDate.Honest.Online.Common

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalAcl2Bbs
import OriginalAcl2EphRows

/-! The common ACL2 alist contains the portable CD5 column record, native
EPH comparison rows and the exact presentation, request and read cells.
The E1 interpretation for intermediate EPH operands is fixed separately.
A decoded record is untrusted until the registered checks have succeeded. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript SharedShaXmd Socket
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

namespace CommonEvidence

abbrev Value := Acl2ExportValue

structure Payload (L disclosed count limbs reps : Nat) where
  presentation : ByteArray
  nonce : ByteArray
  context : Octets
  envelope : Octets
  credential : Nat
  plugin : Nat
  shaCells : Value
  shakeCells : Value
  bbs : OriginalAcl2Bbs.Decoded L disclosed count
  wire : Octets
  params : Octets
  inner : Octets
  root : Octets
  comparisons : EphSourceComparisons BlsG1 TomSource.Point limbs reps

structure Decoded (L disclosed count limbs reps : Nat) extends Payload L disclosed count limbs reps where
  target : ByteArray

def nat : Value → Option Nat
  | .integer (.ofNat i) => some i
  | _ => none

def octetField (value : Value) (key : String) : Option Octets :=
  (value.field key).bind Acl2ExportValue.readOctets

def readRest (bls : Value → Option BlsG1) (L disclosed count limbs reps : Nat)
    (value : Value) : Option (Payload L disclosed count limbs reps) := do
  let .symbol ":ocmp-v1" ← value.field ":format" | none
  let presentation ← octetField value ":presentation"
  let nonce ← octetField value ":nonce"
  let context ← octetField value ":context"
  let envelope ← octetField value ":envelope"
  let credential ← (value.field ":credential-index").bind nat
  let plugin ← (value.field ":plugin-index").bind nat
  let shaCells ← value.field ":sha-cells"
  let shakeCells ← value.field ":shake-cells"
  let bbs ← OriginalAcl2Bbs.read L disclosed count value
  let eph ← value.field ":eph"
  let wire ← octetField eph ":wire"
  let params ← octetField eph ":params"
  let inner ← octetField eph ":inner-sha"
  let root ← octetField eph ":root"
  let comparisons ← RecordedEphRows.OriginalAcl2.readComparisons bls value limbs reps
  return ⟨bytes presentation, bytes nonce, context, envelope, credential, plugin,
    shaCells, shakeCells, bbs, wire, params, inner, root, comparisons⟩

def read (bls : Value → Option BlsG1) (L disclosed count limbs reps : Nat)
    (value : Value) : Option (Decoded L disclosed count limbs reps) :=
  value.readOriginalTarget.bind fun target =>
    (readRest bls L disclosed count limbs reps value).map fun rest => ⟨rest, target⟩

theorem read_invalid (bls : Value → Option BlsG1) (L disclosed count limbs reps : Nat) :
    read bls L disclosed count limbs reps (.symbol ":invalid") = none := rfl

theorem read_target {bls : Value → Option BlsG1} {L disclosed count limbs reps : Nat}
    {value : Value} {out : Decoded L disclosed count limbs reps}
    (ok : read bls L disclosed count limbs reps value = some out) :
    value.readOriginalTarget = some out.target := by
  obtain ⟨t, ht, hr⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp hr
  rw [← eq]
  exact ht

end CommonEvidence
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

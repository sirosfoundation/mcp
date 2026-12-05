-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OperationalFullSourceReader

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp SharedShaXmd

/-- Logical ACL2 values occurring in an accepted-field export. The
    constructor mapping is the Lisp value representation, before any
    typed source point or scalar interpretation. -/
inductive Acl2ExportValue where
  | nil
  | symbol (name : String)
  | integer (word : Int)
  | cons (first rest : Acl2ExportValue)

namespace Acl2ExportValue

/-- First matching keyword row of a source alist. -/
def field (label : String) : Acl2ExportValue → Option Acl2ExportValue
  | .cons (.cons (.symbol name) value) rest => if name = label then some value else field label rest
  | .cons _ rest => field label rest
  | _ => none

def octetWord : Acl2ExportValue → Option UInt8
  | .integer (.ofNat value) => if value < 256 then some (UInt8.ofNat value) else none
  | _ => none

/-- Decode a proper octet list and keep the original byte order. -/
def readOctets : Acl2ExportValue → Option (List UInt8)
  | .nil => some []
  | .cons first rest => do
    let head ← first.octetWord
    let tail ← rest.readOctets
    pure (head :: tail)
  | _ => none

def ofOctets : List UInt8 → Acl2ExportValue
  | [] => .nil
  | head :: tail => .cons (.integer (.ofNat head.toNat)) (ofOctets tail)

theorem readOctets_ofOctets (bytes : List UInt8) : (ofOctets bytes).readOctets = some bytes := by
  induction bytes with
  | nil => rfl
  | cons head tail ih =>
    have width : head.toNat < 256 := head.toBitVec.isLt
    simp [ofOctets, readOctets, octetWord, width, ih]

/-- Match the existing ACL2 `ep-accepted-field :target` on the actual
    `ep-public-accepted-fields` success layout. Failure or a malformed
    export has no signing target. -/
def readOriginalTarget (value : Acl2ExportValue) : Option ByteArray :=
  ((value.field ":target").bind readOctets).map AcceptedTranscript.bytes

theorem readOriginalTarget_of_targetRow (target : List UInt8) (rest : Acl2ExportValue) :
    readOriginalTarget (.cons (.cons (.symbol ":target") (ofOctets target)) rest) =
      some (AcceptedTranscript.bytes target) := by
  simp [readOriginalTarget, field, readOctets_ofOctets]

theorem readOriginalTarget_invalid : readOriginalTarget (.symbol ":invalid") = none := rfl

end Acl2ExportValue

structure DecodedOriginalExport where
  fields : Acl2ExportValue
  target : ByteArray
  targetRead : fields.readOriginalTarget = some target

namespace DecodedOriginalExport

def read (value : Acl2ExportValue) : Option DecodedOriginalExport :=
  match targetRead : value.readOriginalTarget with
  | some target => some ⟨value, target, targetRead⟩
  | none => none

theorem target_read (value : Acl2ExportValue) :
    (read value).map (·.target) = value.readOriginalTarget := by
  unfold read
  split <;> simp_all

end DecodedOriginalExport

/-- Supply the pure source field exporter. Its result has the original
    ACL2 tagged layout, so the read target is obtained independently of
    the interpretation of the arithmetic operands in that export. -/
def stagedAcl2Export (registered : Bool) (credentials : SourceCredentialReadPlan)
    (deviceSlots : VerifierReadAlists → List (Option SourceDeviceReadPlan)) (selectedPlugin : Nat)
    (emitFields : VerifierReadAlists → Acl2ExportValue) : StagedFullSourceProgram DecodedOriginalExport where
  registered := registered
  credentials := credentials
  deviceSlots := deviceSlots
  selectedPlugin := selectedPlugin
  finish cache := DecodedOriginalExport.read (emitFields cache)

theorem stagedAcl2Export_readTarget_eval (registered : Bool) (credentials : SourceCredentialReadPlan)
    (deviceSlots : VerifierReadAlists → List (Option SourceDeviceReadPlan)) (selectedPlugin : Nat)
    (emitFields : VerifierReadAlists → Acl2ExportValue)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    let program := stagedAcl2Export registered credentials deviceSlots selectedPlugin emitFields
    evalVerifierReads sha shake (program.readTarget DecodedOriginalExport.target) =
      if registered then (emitFields (program.fixedAcquire sha shake)).readOriginalTarget else none := by
  intro program
  rw [program.readTarget_eval]
  cases registered <;> simp [program, stagedAcl2Export, DecodedOriginalExport.target_read]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.stagedAcl2Export_readTarget_eval

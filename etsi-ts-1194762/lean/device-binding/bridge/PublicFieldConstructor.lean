-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StagedEvidenceReadback

/-! Literal constructors corresponding to ep-public-accepted-fields,
ep-cd5-wire-columns and ep-accepted-bbs-wire-fields on proper ACL2 lists.
The source point encoder is a parameter. No point decoding law is assumed. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.CommonEvidence.PublicFields
open AcceptedTranscript
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def row (label : String) (entry tail : Value) : Value :=
  .cons (.cons (.symbol label) entry) tail

def get (v : Value) (key : String) : Value := (v.field key).getD .nil

def nth : Nat → Value → Value
  | 0, .cons a _ => a
  | n+1, .cons _ t => nth n t
  | _, _ => .nil

def points (encode : Value → Value) : Value → Value
  | .cons a t => .cons (encode a) (points encode t)
  | _ => .nil

def columns (encode : Value → Value) (p : Value) : Value :=
  .cons (encode (nth 0 p)) <| .cons (encode (nth 1 p)) <| .cons (encode (nth 2 p)) <|
  .cons (nth 3 p) <| .cons (nth 4 p) <| .cons (nth 5 p) <| .cons (nth 6 p) <|
  .cons (nth 7 p) <| .cons (points encode (nth 8 p)) <| .cons (nth 9 p) <|
  .cons (nth 10 p) .nil

def wire (encode : Value → Value) (b e : Value) : Value :=
  row ":issuer-wire" (get b ":issuer-wire") <|
  row ":header" (get b ":header") <|
  row ":presentation-header" (get b ":presentation-header") <|
  row ":proof-wire" (get b ":proof-wire") <|
  row ":proof" (columns encode (get b ":proof")) <|
  row ":signature-p1" (encode (get b ":signature-p1")) <|
  row ":signature-q1" (encode (get b ":signature-q1")) <|
  row ":signature-h" (points encode (get b ":signature-h")) <|
  row ":commitment-generators" (points encode (get b ":commitment-generators")) <|
  row ":disclosure-indexes" (get b ":disclosure-indexes") <|
  row ":committed-indexes" (get b ":committed-indexes") <|
  row ":signed-indexes" (nth 2 (get e ":view")) <|
  row ":disclosures" (get b ":disclosures") <|
  row ":outer-commitments" (points encode (get b ":outer-commitments")) <|
  row ":domain" (get b ":domain") <|
  row ":domain-address" (get b ":domain-address") <|
  row ":challenge-address" (get b ":challenge-address") <|
  row ":challenge" (get b ":challenge") .nil

def portable (encode : Value → Value) (record : Value) : Value :=
  wire encode (get record ":bbs") (get record ":eph")

structure Result where
  target : ByteArray
  credentials : Value
  pluginProofs : Value
  envelope : Octets
  bbs : Value
  eph : Value

def emit (presentation nonce : ByteArray) (context : Octets) (credential plugin : Nat)
    (cells : VerifierReadAlists) : Option Result → Value
  | none => .symbol ":invalid"
  | some r =>
    row ":target" (.ofOctets (octets r.target)) <|
    row ":presentation" (.ofOctets (octets presentation)) <|
    row ":nonce" (.ofOctets (octets nonce)) <|
    row ":context" (.ofOctets context) <|
    row ":credential-index" (.integer (.ofNat credential)) <|
    row ":plugin-index" (.integer (.ofNat plugin)) <|
    row ":credentials" r.credentials <| row ":plugin-proofs" r.pluginProofs <|
    row ":envelope" (.ofOctets r.envelope) <|
    row ":bbs" r.bbs <| row ":eph" r.eph <|
    row ":sha-cells" (putCells cells.sha) <| row ":shake-cells" (putCells cells.shake) .nil

variable (pres nonce : ByteArray) (ctx : Octets) (cred plugin : Nat)
  (cells : VerifierReadAlists) (encode : Value → Value) (r : Result)

theorem portable_emit :
    portable encode (emit pres nonce ctx cred plugin cells (some r)) =
      wire encode r.bbs r.eph := by rfl

theorem signed_source :
    (portable encode (emit pres nonce ctx cred plugin cells (some r))).field ":signed-indexes" =
      some (nth 2 (get r.eph ":view")) := by rfl

theorem retained_columns (p : Value) :
    nth 8 (columns encode p) = points encode (nth 8 p) ∧
    nth 7 (columns encode p) = nth 7 p ∧ nth 10 (columns encode p) = nth 10 p := by
  exact ⟨rfl,rfl,rfl⟩

theorem target_read (result : Option Result) :
    (emit pres nonce ctx cred plugin cells result).readOriginalTarget =
      result.map Result.target := by
  cases result with
  | none => rfl
  | some b =>
    change (Acl2ExportValue.ofOctets (octets b.target)).readOctets.map bytes = some b.target
    rw [Acl2ExportValue.readOctets_ofOctets, Option.map_some, bytes_octets]

theorem retained_read :
    readCells (get (emit pres nonce ctx cred plugin cells (some r)) ":sha-cells") = some cells.sha ∧
    readCells (get (emit pres nonce ctx cred plugin cells (some r)) ":shake-cells") = some cells.shake :=
  ⟨readCells_putCells _,readCells_putCells _⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.CommonEvidence.PublicFields

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalAcl2Target
import RegisteredBbsSourceColumns

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves
namespace OriginalAcl2Bbs

open AcceptedTranscript SharedShaXmd

private def readNat : Acl2ExportValue → Option Nat
  | .integer (.ofNat word) => some word
  | _ => none

private def readList {A : Type} (element : Acl2ExportValue → Option A) : Acl2ExportValue → Option (List A)
  | .nil => some []
  | .cons first rest => do
    let head ← element first
    let tail ← readList element rest
    pure (head :: tail)
  | _ => none

private def readField {A : Type} (record : Acl2ExportValue) (key : String)
    (read : Acl2ExportValue → Option A) : Option A :=
  (record.field key).bind read

/-- The portable E1 word is encoded with the actual ACL2 E1 codec. Lean
checks that the bytes are canonical, lie in the subgroup, and are nonidentity. -/
def readPoint (word : Acl2ExportValue) : Option BlsG1 :=
  word.readOctets.bind (fun octets => readBlsG1 false (bytes octets))

theorem readPoint_of_encoding (point : BlsG1) (nonidentity : point ≠ 0) :
    readPoint (Acl2ExportValue.ofOctets (serializeG1 point)) = some point := by
  rw [readPoint, Acl2ExportValue.readOctets_ofOctets, Option.bind_some, serializeG1, bytes_octets]
  exact readBlsG1_encode point (fun _ zero => nonidentity (Subtype.ext zero))

theorem readPoint_encoding {word : Acl2ExportValue} {point : BlsG1}
    (read : readPoint word = some point) : word.readOctets = some (serializeG1 point) := by
  obtain ⟨encoded, octetRead, pointRead⟩ := Option.bind_eq_some_iff.mp read
  have canonical : serializeG1 point = encoded := by
    rw [serializeG1, (readBlsG1_checked pointRead).1]
    simp [octets, bytes]
  simpa only [canonical] using octetRead

private def readIndex (L : Nat) (word : Acl2ExportValue) : Option (Fin L) := do
  let index ← readNat word
  if h : index < L then some ⟨index,h⟩ else none

private def positiveScalar (word : Nat) : Bool := decide (0 < word ∧ word < blsOrder)

/-- The portable CD5 values after checking their types, dimensions and wire
scalar/point policies. They have not been accepted by a BBS verifier. -/
structure CheckedColumns (undisclosed committed : Nat) where
  columns : BbsSourceColumns undisclosed committed
  firstGood : columns.first.all (· != 0) = true
  commitmentsGood : columns.commitments.all (· != 0) = true
  responsesGood : columns.responses.all positiveScalar = true
  openingsGood : columns.openingsAndChallenge.all positiveScalar = true

/-- Parse exactly the eleven original CD5 fields. The E1 positions are
canonical octet words in the portable source export, not ACL2 literals. -/
def readColumns (undisclosed committed : Nat) (value : Acl2ExportValue) :
    Option (CheckedColumns undisclosed committed) := do
  let fields ← readList some value
  let [abar, bbar, d, ehat, r1hat, r3hat, hiddenField, count, commitments, openings, challenge] := fields
    | none
  let abar ← readPoint abar
  let bbar ← readPoint bbar
  let d ← readPoint d
  let ehat ← readNat ehat
  let r1hat ← readNat r1hat
  let r3hat ← readNat r3hat
  let hiddenResponses ← readList readNat hiddenField
  let count ← readNat count
  let commitments ← readList readPoint commitments
  let openings ← readList readNat openings
  let challenge ← readNat challenge
  if count ≠ committed then none else
    if lengths : hiddenResponses.length = undisclosed ∧ commitments.length = committed ∧ openings.length = committed then
      let columns : BbsSourceColumns undisclosed committed :=
        ⟨abar,bbar,d,ehat,r1hat,r3hat,hiddenResponses,commitments,openings,challenge,lengths.1,lengths.2.1,lengths.2.2⟩
      if guards : columns.first.all (· != 0) = true ∧ columns.commitments.all (· != 0) = true ∧
          columns.responses.all positiveScalar = true ∧ columns.openingsAndChallenge.all positiveScalar = true then
        some ⟨columns, guards.1, guards.2.1, guards.2.2.1, guards.2.2.2⟩
      else none
    else none

/-- The accepted-source BBS clauses read from the portable `:bbs` alist.
Point checks and CD5 reframe run before any pairing or XMD comparison. -/
structure Decoded (L disclosed committed : Nat) where
  proof : CheckedColumns (L - disclosed) committed
  proofWire : Octets
  issuerWire : Octets
  issuer : BlsG2
  issuerRead : readBlsIssuerKey (bytes issuerWire) = some issuer
  header : Octets
  presentationHeader : Octets
  generators : Socket.SigGens BlsG1 L
  pedersen : Socket.PedGens BlsG1
  disclosures : List (Fin L × Nat)
  disclosedCount : disclosures.length = disclosed
  disclosureRange : disclosures.all (fun value => decide (value.2 < blsOrder)) = true
  committedIndexes : List (Fin L)
  committedCount : committedIndexes.length = committed
  signedIndexes : List (Fin L)
  signedMember : signedIndexes.all committedIndexes.contains = true
  domain : Nat
  domainAddress : Octets
  challengeAddress : Octets
  challenge : Nat
  challengeWord : challenge = proof.columns.challenge
  original : proof.columns.frame = proofWire

/-- Read the original root alist's portable BBS field, with fixed registered
width and the expected disclosed/committed counts. Reject unknown point
representations, malformed lists, and disagreements with the physical proof. -/
def read (L disclosed committed : Nat) (record : Acl2ExportValue) : Option (Decoded L disclosed committed) := do
  if L > 128 ∨ disclosed > L ∨ committed > L - disclosed then none else
  let bbs ← record.field ":bbs"
  let proof ← readField bbs ":proof" (readColumns (L - disclosed) committed)
  let proofWire ← readField bbs ":proof-wire" Acl2ExportValue.readOctets
  let issuerWire ← readField bbs ":issuer-wire" Acl2ExportValue.readOctets
  let issuerResult ← match issuerRead : readBlsIssuerKey (bytes issuerWire) with
    | some issuer => some (⟨issuer,issuerRead⟩ : {issuer // readBlsIssuerKey (bytes issuerWire) = some issuer})
    | none => none
  let header ← readField bbs ":header" Acl2ExportValue.readOctets
  let presentationHeader ← readField bbs ":presentation-header" Acl2ExportValue.readOctets
  let p1 ← readField bbs ":signature-p1" readPoint
  let q1 ← readField bbs ":signature-q1" readPoint
  let hs ← readField bbs ":signature-h" (readList readPoint)
  let pedersen ← readField bbs ":commitment-generators" (readList readPoint)
  let [y0,y1] := pedersen | none
  let di ← readField bbs ":disclosure-indexes" (readList (readIndex L))
  let ci ← readField bbs ":committed-indexes" (readList (readIndex L))
  let signed ← readField bbs ":signed-indexes" (readList (readIndex L))
  let values ← readField bbs ":disclosures" (readList readNat)
  let outer ← readField bbs ":outer-commitments" (readList readPoint)
  let domain ← readField bbs ":domain" readNat
  let domainAddress ← readField bbs ":domain-address" Acl2ExportValue.readOctets
  let challengeAddress ← readField bbs ":challenge-address" Acl2ExportValue.readOctets
  let challenge ← readField bbs ":challenge" readNat
  let disclosures := di.zip values
  if di.length ≠ disclosed ∨ values.length ≠ disclosed ∨ outer ≠ proof.columns.commitments ∨
      ¬ di.Pairwise (· < ·) ∨ ¬ ci.Pairwise (· < ·) ∨
      !(ci.all (fun i => !di.contains i)) ∨ domain ≥ blsOrder then none else
    if lengths : hs.length = L ∧ disclosures.length = disclosed ∧ ci.length = committed then
      if words : disclosures.all (fun value => decide (value.2 < blsOrder)) = true ∧
          signed.all ci.contains = true ∧ challenge = proof.columns.challenge ∧ proof.columns.frame = proofWire then
        some ⟨proof, proofWire, issuerWire, issuerResult.val, issuerResult.property, header, presentationHeader,
          ⟨p1,q1,fun i => hs[i.val]'(lengths.1 ▸ i.isLt)⟩, ⟨y0,y1⟩, disclosures, lengths.2.1,
          words.1, ci, lengths.2.2, signed, words.2.1, domain, domainAddress, challengeAddress,
          challenge, words.2.2.1, words.2.2.2⟩
      else none
    else none

namespace Decoded

variable {L disclosed committed : Nat}

def committedAt (record : Decoded L disclosed committed) (i : Fin committed) : Fin L :=
  record.committedIndexes[i.val]'(show i.val < record.committedIndexes.length from by
    simpa only [record.committedCount] using i.isLt)

def rows (record : Decoded L disclosed committed) : CD7SourceRows BlsG1 L (L - disclosed) committed :=
  record.proof.columns.rows record.generators record.pedersen record.domain record.disclosures
    record.committedAt record.presentationHeader

/-- The selected issuer's domain check uses the exact registered issuer wire,
original header and generator words on the same table as the challenge. -/
def domainAgrees (record : Decoded L disclosed committed) (table : ByteArray → BindingDigest) : Bool :=
  decide (record.domainAddress = bbsDomainPayload record.issuerWire record.header record.generators ∧
    sourceFixedExpand (fun key => table (bytes key)) record.domainAddress bbsDomainDst % blsOrder = record.domain)

/-- Check the interpreted source pairing equation and source challenge
preimage and scalar against the original portable record and public table. -/
noncomputable def projection {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    {limbs : Nat} (base : BbsEphRequest limbs committed L)
    (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (table : ByteArray → BindingDigest) (credential : PresentationCredential)
    (record : Decoded L credential.disclosed.length committed) :
    let fixed := primitives base pair bp2 record.issuer
    Option (AcceptedBbsSourceProjection fixed.suite.arithmetic fixed.suite.e1Octets fixed.decoder fixed.suite.pairing
      fixed.issuer table credential L committed) := by
  let columns := record.proof.columns
  if guards : record.proofWire = credential.bbsProof ∧
      pair columns.abar record.issuer + pair columns.bbar (-bp2) = 0 ∧
      RegisteredCurveSuite.arithmetic.challengePreimage serializeG1 (record.rows.inputs 0) = record.challengeAddress ∧
      sourceFixedExpand (fun key => table (bytes key)) record.challengeAddress bbsChallengeDst % blsOrder = record.challenge then
    refine some (acceptedBbsProjection base pair bp2 record.issuer table credential columns record.generators
      record.pedersen record.domain record.disclosures
      record.committedAt
      record.presentationHeader record.challengeAddress (record.original.trans guards.1) ?_ ?_ ?_ ?_ ?_
      guards.2.1 guards.2.2.1 (guards.2.2.2.trans record.challengeWord))
    · intro p hp
      exact bne_iff_ne.mp (List.all_eq_true.mp record.proof.firstGood p hp)
    · intro p hp
      exact bne_iff_ne.mp (List.all_eq_true.mp record.proof.commitmentsGood p hp)
    · intro x hx
      exact of_decide_eq_true (List.all_eq_true.mp record.proof.responsesGood x hx)
    · intro x hx
      exact of_decide_eq_true (List.all_eq_true.mp record.proof.openingsGood x hx)
    · intro x hx
      exact of_decide_eq_true (List.all_eq_true.mp record.disclosureRange x hx)
  else exact none

end Decoded
end OriginalAcl2Bbs
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.OriginalAcl2Bbs.read
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.OriginalAcl2Bbs.Decoded.projection

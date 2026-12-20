-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ConfiguredBbsIssuer
import DeviceBinding.G9DeviceRequest

/-! # The registered BBS port over a fresh request nonce

The presentation nonce varies across outputs of one oracle experiment. The
schema, issuer point, generators, signed positions and request context are
fixed. A successful original read supplies the responses and public fields.
The Annex challenge bytes are unchanged and determine the statement's nonce.
-/

namespace DeviceBinding.AcceptedTranscript.G9

open Socket Star

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

structure RuntimeBbsStatement (L N : Nat) where
  fields : BbsPortStatement L N
  nonce : { n : ByteArray // n.size ≤ 64 }

variable {limbs coreCount L : Nat} (base : BbsEphRequest limbs coreCount L)

/-- The nonce is read from the exact selected presentation header. -/
def runtimeBbsNonce (s : RuntimeBbsStatement L coreCount) : Option ByteArray :=
  some s.nonce.val

private theorem octets_length (word : ByteArray) : (octets word).length = word.size := by
  cases word
  simp [octets, ByteArray.size]

private theorem nonceWidth {n : ByteArray} (h : n.size ≤ 64) : (octets n).length < 256 ^ 4 := by
  rw [octets_length]
  exact h.trans_lt (by decide)

private theorem runtimePayload_inj {s t : RuntimeBbsStatement L coreCount} {a b : BbsPortFirst coreCount}
    (h : bbsPortPayload (atNonce base s.nonce.val).bbsPortRequest s.fields a =
      bbsPortPayload (atNonce base t.nonce.val).bbsPortRequest t.fields b) : s = t ∧ a = b := by
  obtain ⟨fieldsEqual, firstEqual, headersEqual⟩ :=
    bbsPortPayload_inj_headers _ _ base.width h
  have nonceOctets := (framePresentationHeader_inj (nonceWidth s.nonce.property)
    (nonceWidth t.nonce.property) headersEqual).1
  have nonceEqual := Subtype.ext (by simpa only [bytes_octets] using congrArg bytes nonceOctets)
  exact ⟨by cases s; cases t; cases fieldsEqual; cases nonceEqual; rfl, firstEqual⟩

variable {Out GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (original : Out → Σ n : ByteArray, BbsEphOutput (atNonce base n))
variable (width : ∀ o, (original o).1.size ≤ 64)

/-- Same CD-7 checks, first-message equations and payload for every accepted nonce. -/
def runtimeBbsVerifierPort : ScalarVerifierPort Out where
  Stmt := RuntimeBbsStatement L coreCount
  Proof := Agm.Bbs.Proof BLSScalar
  Commit := BbsPortFirst coreCount
  fs := {
    checks s := (bbsPortFs (atNonce base s.nonce.val).bbsPortRequest (base.pairingData pairing bp2)).checks s.fields
    firstMsg s := (bbsPortFs (atNonce base s.nonce.val).bbsPortRequest (base.pairingData pairing bp2)).firstMsg s.fields
    chal _ a := a.c.val }
  statement o := ⟨BbsPortStatement.ofNative L coreCount (original o).2.bbs.statement, (original o).1, width o⟩
  proof o := (original o).2.bbs.proof
  payload s := bbsPortPayload (atNonce base s.nonce.val).bbsPortRequest s.fields
  payload_inj _ _ _ _ := runtimePayload_inj base

local notation "V" => runtimeBbsVerifierPort base pairing bp2 original width

theorem runtimeBbsNonce_original (o : Out) : runtimeBbsNonce ((V).statement o) = some (original o).1 := rfl

/-- The CD-10 extractor on the nonce-spanning real port. The native pairing
    data and issuer domain stay fixed while the original nonce varies. -/
def runtimeBbsCorePort {K : Type} (keyGen : ProbComp K)
    (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
    (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
    (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
    (nondegenerate : ∀ point : BlsG1, pairing point bp2 = 0 → point = 0) :
    ScalarCorePort V ((base.issuerSetup bp2).issuerModel keyGen key sign) base.pedersen where
  sg := base.generators
  commitments s := List.ofFn s.fields.commitments
  committedIndexes _ := List.ofFn base.layout.layout.indexes
  disclosed s := bbsSocketDisclosures L (s.fields.native (atNonce base s.nonce.val).bbsPortRequest)
  domain s := s.fields.domain
  pk _ := issuer
  extract s := extractBbsCore (base.pairingData pairing bp2)
    (s.fields.socketView (atNonce base s.nonce.val).bbsPortRequest)
  sound k s a b honest pair := by
    change (bbsPortFs (atNonce base s.nonce.val).bbsPortRequest (base.pairingData pairing bp2)).TranscriptPair
      s.fields a b at pair
    have honestPoint := point.symm.trans (congrArg ConfiguredBbsPublicKey.point honest)
    exact extractBbsCore_sound (base.pairingData pairing bp2)
      (s.fields.socketView (atNonce base s.nonce.val).bbsPortRequest) honestPoint nondegenerate
      (bbsPortFs_pair _ _ pair)

/-- The variable-nonce port emits the original Annex BBS challenge payload. -/
theorem runtimeBbsPayload_original (o : Out) :
    (V).payload ((V).statement o) ((V).fs.firstMsg ((V).statement o) ((V).proof o)) =
      bytes (original o).2.bbs.challengePayload := by
  let r := atNonce base (original o).1
  let s := BbsPortStatement.ofNative L coreCount (original o).2.bbs.statement
  let pf := (original o).2.bbs.proof
  change bbsPortPayload r.bbsPortRequest s (bbsPortFirstMsg r.bbsPortRequest s pf) = _
  unfold bbsPortPayload
  rw [show (bbsPortFirstMsg r.bbsPortRequest s pf).native = Agm.Bbs.firstMsg (s.native r.bbsPortRequest) pf
    from bbsPortFs_first_native r.bbsPortRequest (base.pairingData pairing bp2) s pf]
  rw [(readBbsVerifierInput_fitsPort (original o).2.bbsRead).2]
  rfl

/-- The actual native BBS acceptance at the supplied ideal challenge answer. -/
theorem runtimeBbsAcceptance_original (o : Out) (c : BLSScalar) :
    (V).fs.accepts ((V).statement o) ((V).proof o) c.val =
      (Agm.Bbs.fs (base.pairingData pairing bp2)).accepts (original o).2.bbs.statement (original o).2.bbs.proof c := by
  let r := atNonce base (original o).1
  let s := BbsPortStatement.ofNative L coreCount (original o).2.bbs.statement
  change (bbsPortFs r.bbsPortRequest (base.pairingData pairing bp2)).accepts s (original o).2.bbs.proof c.val = _
  rw [bbsPortFs_accepts, (readBbsVerifierInput_fitsPort (original o).2.bbsRead).2]

/-- Both sides read the same points from the same original selected credential. -/
theorem runtimeBbsCommitments_original (o : Out) :
    List.ofFn ((V).statement o).fields.commitments =
      List.ofFn ((DeviceCanonicalCodecs.Stmt.decoded (deviceCodec base))
        ((runtimeDevicePort base original).statement o)).coreCommitments := by
  have hBbs := congrArg Agm.Bbs.Stmt.C (readBbsVerifierInput_fitsPort (original o).2.bbsRead).2
  have hDevice := readBbsVerifierInput_commitmentPoints (original o).2.bbsRead
  change _ = List.ofFn (DeviceCanonicalCodecs.Stmt.decoded (deviceCodec base)
    (toDeviceStmt base (original o).2.retained.retained.2.statement)).coreCommitments
  rw [decoded_toDeviceStmt]
  exact hBbs.trans hDevice.symm

end DeviceBinding.AcceptedTranscript.G9

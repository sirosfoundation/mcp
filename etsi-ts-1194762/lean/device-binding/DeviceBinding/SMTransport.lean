-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LinkTransport

namespace DeviceBinding.AcceptedTranscript

/-- Canonical source fields retained by one A.7.2.7.4 response. -/
structure SocketSMResponse where
  alpha : Nat
  blindings : Nat × Nat
  pa : PAResponse Nat

def SocketSMResponse.toNative (z : SocketSMResponse) : SMResponse TomScalar :=
  ⟨z.alpha, (z.blindings.1, z.blindings.2), TomLinkInterpretation.response z.pa⟩

/-- Apply the exact response scalar to the nonce point of the selected proof. -/
def p256RoundMultiple (K : P256Point) (alpha : Nat) : P256Point :=
  let _ : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
  (alpha : P256Scalar) • K

private theorem p256RoundCoordinates {Q : P256Point} {xy : Nat × Nat}
    (h : p256CanonicalCoordinates Q = some xy) :
    Q ≠ 0 ∧ p256Coordinates Q = ((xy.1 : TomScalar), (xy.2 : TomScalar)) := by
  cases Q with
  | zero => cases h
  | some x y equation =>
    have hxy : (x.val, y.val) = xy := Option.some.inj h
    rw [← hxy]
    exact ⟨WeierstrassCurve.Affine.Point.some_ne_zero equation, by simp [p256Coordinates]⟩

namespace TomLinkInterpretation

variable {Source : Type} (src : TomLinkInterpretation Source)

def smFirst (first : SMFirst Source) : SMFirst TomPoint :=
  ⟨(src.point first.C_U.1, src.point first.C_U.2),
    (src.point first.C_V.1, src.point first.C_V.2), src.announcement first.pa⟩

/-- The selected source round's actual checks. `scaled` is the canonical
    pair from the source P-256 scale, with `none` for its identity. -/
def sourceSMChecks (scaled : Option (Nat × Nat)) (linked : Source × Source) (first : SMFirst Source)
    (bit e : Nat) (response : SocketSMResponse) : Prop :=
  response.alpha ≠ 0 ∧ response.alpha < p256Order ∧ (bit = 0 ∨ bit = 1) ∧
  ∃ xy, scaled = some xy ∧
    (src.commit xy.1 response.blindings.1, src.commit xy.2 response.blindings.2) = first.selected bit ∧
    src.sourceChecks (first.paCommitments linked) first.pa e response.pa

/-- Transport the exact opened point and PA equations. The only P-256
    arithmetic comparison is at the original nonce point and response scalar. -/
theorem smRoundVerify_of_sourceChecks {K : P256Point} {scaled : Option (Nat × Nat)}
    {linked : Source × Source} {first : SMFirst Source} {bit e : Nat} {response : SocketSMResponse}
    (hScale : p256CanonicalCoordinates (p256RoundMultiple K response.alpha) = scaled)
    (hChecks : src.sourceSMChecks scaled linked first bit e response) :
    let _ : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
    SMRoundVerify (N := P256Scalar) tomGT tomHT p256Coordinates K (src.point linked.1, src.point linked.2)
      (src.smFirst first) bit (e : TomScalar) response.toNative := by
  obtain ⟨hAlpha, hBound, hBit, xy, hFinite, hOpen, hPA⟩ := hChecks
  obtain ⟨hNonidentity, hCoordinates⟩ := p256RoundCoordinates (hScale.trans hFinite)
  let _ : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
  refine ⟨hAlpha, hBound, hBit, hNonidentity, ?_, src.paVerify_of_sourceChecks hPA⟩
  have h := congrArg (fun p : Source × Source => (src.point p.1, src.point p.2)) hOpen
  change tomCommitPoint tomGT tomHT (p256Coordinates (p256RoundMultiple K response.alpha))
    response.toNative.blindings = (src.smFirst first).selected bit
  rw [hCoordinates]
  by_cases zero : bit = 0 <;>
    simpa [commit, src.pointAdd, src.pointScale, src.pointGT, src.pointHT, smFirst,
      SMFirst.selected, zero, tomCommitPoint, tomCommit_apply, SocketSMResponse.toNative] using h

end TomLinkInterpretation

/-- Exactly the `smChecks` family of the parsed device verifier. -/
def deviceSMClause {limbs reps bits : Nat} {profile : Profile}
    (order : ∀ Q : P256Point, p256Order • Q = 0) (GT HT : TomPoint)
    (first : DeviceAnnouncements BlsG1 TomPoint limbs reps)
    (words : ChallengeWords profile limbs reps bits) (reply : SMRound → SMResponse TomScalar) : Prop :=
  ∀ i,
    let _ : Module P256Scalar P256Point := p256ScalarModule order
    SMRoundVerify (N := P256Scalar) GT HT p256Coordinates first.noncePoint first.linkedPoint
      (first.sm i) (words.smBit i).toNat (paChallenge words i : TomScalar) (reply i)

theorem ParsedDeviceVerify.deviceSMClause {cfg : TransferConfig} {profile : Profile}
    {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
    {Y0 Y1 : BlsG1} {GT HT : TomPoint} {statement : PublicStatement BlsG1}
    {first : DeviceAnnouncements BlsG1 TomPoint statement.commitments.length cfg.reps}
    {words : ChallengeWords profile statement.commitments.length cfg.reps cfg.bc}
    {reply : DeviceResponses statement.commitments.length cfg.reps}
    (h : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg statement first words reply) :
    deviceSMClause order GT HT first words reply.sm :=
  h.smChecks

/-- The selected source scalar-multiplication inputs in their original round order. -/
structure SocketSMInputs (Source : Type) where
  message : ByteArray
  verifierNonce : ByteArray
  bindingDigest : Octets
  noncePoint : Nat × Nat
  linkedPoint : Source × Source
  first : SMRound → SMFirst Source
  response : SMRound → SocketSMResponse
  bit : SMRound → Nat
  challenge : SMRound → Nat

/-- Agreement at the original nonce point, each stored alpha word, and the
    two indexed public answers. The P-256 scale maps identity to `none`. -/
structure RegisteredSMAgreement {Source : Type} {limbs coreCount L : Nat} {profile : Profile}
    {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
    {wire : CanonicalSelectedBbsReadback r envelope input} (frame : CanonicalSelectedEphFrame wire)
    (src : TomLinkInterpretation Source) (source : SocketSMInputs Source)
    (scale : (Nat × Nat) → Nat → Option (Nat × Nat))
    (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc) : Prop where
  message : source.message = frame.message
  nonce : source.verifierNonce = r.nonce
  digest : source.bindingDigest = frameUint 32 answer.1.val
  noncePoint : p256CanonicalCoordinates frame.points.noncePoint = some source.noncePoint
  linkedPoint : (src.point source.linkedPoint.1, src.point source.linkedPoint.2) = frame.points.announcements.linkedPoint
  first : ∀ i, src.smFirst (source.first i) = frame.points.announcements.sm i
  response : ∀ i, (source.response i).toNative = frame.proof.responses.sm i
  bit : ∀ i, source.bit i = (answer.2.smBit i).toNat
  challenge : ∀ i, source.challenge i = paChallenge answer.2 i
  scale : ∀ i,
    p256CanonicalCoordinates (p256RoundMultiple frame.points.noncePoint (source.response i).alpha) =
      scale source.noncePoint (source.response i).alpha

/-- Transport all checked scalar-multiplication rounds to the same registered
    reader result, at the exact original bytes and binding address. -/
theorem readRegisteredBbsEphOutput_sm_of_source {Source : Type} {limbs coreCount L : Nat}
    {profile : Profile} {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {input : ByteArray}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (frame : CanonicalSelectedEphFrame wire)
    (src : TomLinkInterpretation Source) (source : SocketSMInputs Source)
    (scale : (Nat × Nat) → Nat → Option (Nat × Nat))
    (answer : DeviceAnswer profile limbs registration.native.transfer.reps registration.native.transfer.bc)
    (agreement : RegisteredSMAgreement frame src source scale answer)
    (hChecks : ∀ i, src.sourceSMChecks (scale source.noncePoint (source.response i).alpha)
      source.linkedPoint (source.first i) (source.bit i) (source.challenge i) (source.response i))
    (domain : BLSScalar)
    (hGenerators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (hDomain : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) = some domain) :
    ∃ output : BbsEphOutput registration.native,
      readRegisteredBbsEphOutput base request envelope input = some ⟨registration, output⟩ ∧
      output.envelope = envelope ∧ output.presentation = input ∧
      output.retained.selected = wire.selected ∧ output.retained.plugin = wire.plugin ∧
      output.bbs.issuer = base.issuer ∧ output.bbs.proof = wire.words.nativeProof ∧
      output.bbs.statement.cidx = (List.ofFn base.layout.layout.indexes).map Fin.val ∧
      output.bbs.statement.C = List.ofFn wire.words.commitments ∧
      output.bbs.statement.ctx = framePresentationHeader (octets source.verifierNonce) base.scope.context ∧
      output.retained.retained.2.statement.val = source.message ∧
      output.retained.retained.2.wire.proof = bytes wire.plugin.proof ∧
      (∀ j, base.layout.layout.indexes (base.layout.layout.position j) = base.layout.layout.limbsSignedIndex j) ∧
      source.verifierNonce = request.nonce ∧
      registration.native.codec.hashIn output.retained.retained.2.statement
        output.retained.retained.2.wire.first = (source.message, frame.proof.wire.tail) ∧
      source.bindingDigest = frameUint 32 answer.1.val ∧
      deviceSMClause p256_order_annihilates tomGT tomHT
        (registration.native.codec.nativeFirst output.retained.retained.2.statement
          output.retained.retained.2.wire.first) answer.2 output.retained.retained.2.wire.responses.sm := by
  let r := registration.native
  obtain ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, _, _, _, hC,
    hIndexes, hContext, hMessage, hProof, hKey, hFirst, hResponses, _⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames registration wire frame domain hGenerators hDomain
  let statement := output.retained.retained.2.statement
  let first := output.retained.retained.2.wire.first
  have hNativeFirst := frame.nativeFirst_of_retained statement first hMessage hFirst
  have hNonce : source.verifierNonce = request.nonce := agreement.nonce
  have hSigningInput : statement.val = source.message := hMessage.trans agreement.message.symm
  have hAddress := hKey.trans (congrArg (fun m => (m, frame.proof.wire.tail)) agreement.message.symm)
  refine ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, hIndexes, hC,
    ?_, hSigningInput, hProof, base.layout.layout.atPosition, hNonce, hAddress, agreement.digest, ?_⟩
  · rw [hNonce]
    exact hContext
  · change deviceSMClause p256_order_annihilates tomGT tomHT
      (r.codec.nativeFirst statement first) answer.2 output.retained.retained.2.wire.responses.sm
    rw [hNativeFirst, hResponses]
    intro i
    have h := src.smRoundVerify_of_sourceChecks (agreement.scale i) (hChecks i)
    rw [agreement.linkedPoint, agreement.first i, agreement.response i, agreement.bit i, agreement.challenge i] at h
    exact h

end DeviceBinding.AcceptedTranscript

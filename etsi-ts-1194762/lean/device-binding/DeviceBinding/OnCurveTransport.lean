-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LinkTransport

namespace DeviceBinding.AcceptedTranscript

namespace TomLinkInterpretation

variable {Source : Type} (src : TomLinkInterpretation Source)

def onCurveFirst (first : OnCurve.First Source) : OnCurve.First TomPoint :=
  ⟨src.point first.xSq, src.point first.xCube, src.point first.ySq, fun i => src.point (first.ann i)⟩

/-- The six equalities exposed by ACL2's `ep-on-curve-verify-linear-checks`.
    The fixed coefficient is the same Annex P-256 constant in both verifiers. -/
def sourceOnCurveChecks (cq : Source × Source) (first : OnCurve.First Source)
    (e : Nat) (z : Fin 8 → Nat) : Prop :=
  let check := fun i lhs p => lhs = src.add (first.ann i) (src.scale p e)
  let residual := src.sub (src.add (src.sub first.ySq first.xCube) (src.scale cq.1 3))
    (src.scale src.gt p256BInteger)
  check 0 (src.commit (z 0) (z 1)) cq.1 ∧
  check 1 (src.commit (z 2) (z 3)) cq.2 ∧
  check 2 (src.add (src.scale cq.1 (z 0)) (src.scale src.ht (z 4))) first.xSq ∧
  check 3 (src.add (src.scale first.xSq (z 0)) (src.scale src.ht (z 5))) first.xCube ∧
  check 4 (src.add (src.scale cq.2 (z 2)) (src.scale src.ht (z 6))) first.ySq ∧
  check 5 (src.scale src.ht (z 7)) residual

/-- Transport the exact source curve equations under the existing Tom operation
    interpretation. The P-256 coefficient is a literal, so this clause needs
    no agreement on P-256 point arithmetic. -/
theorem onCurveVerify_of_sourceChecks {cq : Source × Source} {first : OnCurve.First Source}
    {e : Nat} {z : Fin 8 → Nat} (h : src.sourceOnCurveChecks cq first e z) :
    OnCurve.Verify tomGT tomHT (src.point cq.1) (src.point cq.2) p256B
      (src.onCurveFirst first) (e : TomScalar) (fun i => (z i : TomScalar)) := by
  obtain ⟨hx, hy, hxSq, hxCube, hySq, hz⟩ := h
  have x := congrArg src.point hx
  have y := congrArg src.point hy
  have xSq := congrArg src.point hxSq
  have xCube := congrArg src.point hxCube
  have ySq := congrArg src.point hySq
  have zero := congrArg src.point hz
  simp only [commit, src.pointAdd, src.pointSub, src.pointScale, src.pointGT, src.pointHT,
    Nat.cast_ofNat] at x y xSq xCube ySq zero
  exact ⟨x, y, xSq, xCube, ySq, zero⟩

end TomLinkInterpretation

/-- Exactly the `onCurveCheck` clause of the parsed device verifier. -/
def deviceOnCurveClause {limbs reps bits : Nat} {profile : Profile}
    (GT HT : TomPoint) (bx : Nat) (first : DeviceAnnouncements BlsG1 TomPoint limbs reps)
    (words : ChallengeWords profile limbs reps bits) (reply : Fin 8 → TomScalar) : Prop :=
  let cq := foldTom bx first.limbCommitments
  OnCurve.Verify GT HT cq.1 cq.2 p256B first.onCurve (fieldChallenge words.onCurve : TomScalar) reply

theorem ParsedDeviceVerify.deviceOnCurveClause {cfg : TransferConfig} {profile : Profile}
    {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
    {Y0 Y1 : BlsG1} {GT HT : TomPoint} {statement : PublicStatement BlsG1}
    {first : DeviceAnnouncements BlsG1 TomPoint statement.commitments.length cfg.reps}
    {words : ChallengeWords profile statement.commitments.length cfg.reps cfg.bc}
    {reply : DeviceResponses statement.commitments.length cfg.reps}
    (h : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg statement first words reply) :
    deviceOnCurveClause GT HT cfg.bx first words reply.onCurve :=
  h.onCurveCheck

/-- Preserve the actual ordered limb fold, curve first message, eight response
    scalars, and the reduced OnCurve field word. -/
theorem deviceOnCurveClause_of_source {Source : Type} {limbs reps bits : Nat} {profile : Profile}
    (src : TomLinkInterpretation Source) (points : List Source) (sourceFirst : OnCurve.First Source)
    (e : Nat) (z : Fin 8 → Nat) (bx : Nat) (first : DeviceAnnouncements BlsG1 TomPoint limbs reps)
    (words : ChallengeWords profile limbs reps bits) (reply : Fin 8 → TomScalar)
    (hPoints : points.map src.point = first.limbCommitments)
    (hFirst : src.onCurveFirst sourceFirst = first.onCurve)
    (hChallenge : e = fieldChallenge words.onCurve)
    (hReply : (fun i => (z i : TomScalar)) = reply)
    (hChecks : src.sourceOnCurveChecks (src.foldCommitments bx points) sourceFirst e z) :
    deviceOnCurveClause tomGT tomHT bx first words reply := by
  have hx := congrArg Prod.fst (src.pointFoldCommitments bx points)
  have hy := congrArg Prod.snd (src.pointFoldCommitments bx points)
  have h := src.onCurveVerify_of_sourceChecks hChecks
  dsimp only at hx hy
  rw [hx, hy, hPoints, hFirst, hChallenge, hReply] at h
  exact h

/-- These are the retained source verifier's A.7.2.7.5 inputs, with the original
    signing message, verifier nonce and binding digest attached to their field word. -/
structure SocketOnCurveInputs (Source : Type) where
  message : ByteArray
  verifierNonce : ByteArray
  bindingDigest : Octets
  tomCommitments : List Source
  first : OnCurve.First Source
  response : Fin 8 → Nat
  challenge : Nat

structure RegisteredOnCurveAgreement {Source : Type} {limbs coreCount L : Nat} {profile : Profile}
    {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
    {wire : CanonicalSelectedBbsReadback r envelope input} (frame : CanonicalSelectedEphFrame wire)
    (src : TomLinkInterpretation Source) (source : SocketOnCurveInputs Source)
    (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc) : Prop where
  message : source.message = frame.message
  nonce : source.verifierNonce = r.nonce
  digest : source.bindingDigest = frameUint 32 answer.1.val
  commitments : source.tomCommitments.map src.point = List.ofFn frame.tom
  first : src.onCurveFirst source.first = frame.points.announcements.onCurve
  response : (fun i => (source.response i : TomScalar)) = frame.proof.responses.onCurve
  challenge : source.challenge = fieldChallenge answer.2.onCurve

/-- Acceptance of the source curve equations gives the real curve clause on
    the selected registered reader output, at the same original operands. -/
theorem readRegisteredBbsEphOutput_onCurve_of_source {Source : Type} {limbs coreCount L : Nat}
    {profile : Profile} {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {input : ByteArray}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (frame : CanonicalSelectedEphFrame wire)
    (src : TomLinkInterpretation Source) (source : SocketOnCurveInputs Source)
    (answer : DeviceAnswer profile limbs registration.native.transfer.reps registration.native.transfer.bc)
    (agreement : RegisteredOnCurveAgreement frame src source answer)
    (hChecks : src.sourceOnCurveChecks (src.foldCommitments base.transfer.bx source.tomCommitments)
      source.first source.challenge source.response)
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
      (registration.native.codec.nativeStatement output.retained.retained.2.statement base.transfer.bx).val.commitments =
        List.ofFn (fun j => wire.words.commitments (base.layout.layout.position j)) ∧
      (∀ j, base.layout.layout.indexes (base.layout.layout.position j) = base.layout.layout.limbsSignedIndex j) ∧
      source.verifierNonce = request.nonce ∧
      registration.native.codec.hashIn output.retained.retained.2.statement
        output.retained.retained.2.wire.first = (source.message, frame.proof.wire.tail) ∧
      source.bindingDigest = frameUint 32 answer.1.val ∧
      source.challenge = fieldChallenge answer.2.onCurve ∧
      deviceOnCurveClause tomGT tomHT base.transfer.bx
        (registration.native.codec.nativeFirst output.retained.retained.2.statement
          output.retained.retained.2.wire.first) answer.2 output.retained.retained.2.wire.responses.onCurve := by
  let r := registration.native
  obtain ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, _, _, _, hC,
    hIndexes, hContext, hMessage, hProof, hKey, hFirst, hResponses, hCommon⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames registration wire frame domain hGenerators hDomain
  let statement := output.retained.retained.2.statement
  let first := output.retained.retained.2.wire.first
  have hNativeFirst := frame.nativeFirst_of_retained statement first hMessage hFirst
  have hLimbs : (r.codec.nativeStatement statement base.transfer.bx).val.commitments =
      List.ofFn (fun j => wire.words.commitments (base.layout.layout.position j)) := by
    change List.ofFn (fun j => (DeviceCanonicalCodecs.Stmt.decoded r.codec statement).coreCommitments
      (r.layout.layout.position j)) = _
    rw [List.ofFn_injective hCommon]
    rfl
  have hNonce : source.verifierNonce = request.nonce := agreement.nonce
  have hSigningInput : statement.val = source.message := hMessage.trans agreement.message.symm
  have hAddress := hKey.trans (congrArg (fun m => (m, frame.proof.wire.tail)) agreement.message.symm)
  have hCurve := deviceOnCurveClause_of_source src source.tomCommitments source.first source.challenge
    source.response base.transfer.bx (frame.points.announcements.withTom frame.tom) answer.2
    frame.proof.responses.onCurve agreement.commitments agreement.first agreement.challenge agreement.response hChecks
  refine ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, hIndexes, hC,
    ?_, hSigningInput, hProof, hLimbs, base.layout.layout.atPosition, hNonce, hAddress,
    agreement.digest, agreement.challenge, ?_⟩
  · rw [hNonce]
    exact hContext
  · change deviceOnCurveClause tomGT tomHT base.transfer.bx (r.codec.nativeFirst statement first) answer.2
      output.retained.retained.2.wire.responses.onCurve
    rw [hNativeFirst, hResponses]
    exact hCurve

end DeviceBinding.AcceptedTranscript

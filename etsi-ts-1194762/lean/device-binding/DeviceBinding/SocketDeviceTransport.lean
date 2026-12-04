-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.OnCurveTransport
import DeviceBinding.TransferTransport
import DeviceBinding.SMTransport
import DeviceBinding.AcceptedConcreteDeviceCheck

namespace DeviceBinding.AcceptedTranscript

/-- The non-equational guards of the selected source device verifier.
    The finite nonce point is supplied by the existing canonical reader agreement. -/
structure SocketDevicePublicGuards (cfg : TransferConfig) (limbs representative nonceX : Nat) : Prop where
  allowedBits : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128
  validTransfer : cfg.Valid
  viewCount : limbs = 2 * ((256 + cfg.bx - 1) / cfg.bx)
  representativePositive : 0 < representative
  representativeCanonical : representative < p256Order
  nonceXPositive : 0 < nonceX
  nonceXCanonical : nonceX < p256Order

private theorem p256Scalar_ne_zero_of_canonical {x : Nat} (hPos : 0 < x) (hRange : x < p256Order) :
    (x : P256Scalar) ≠ 0 := by
  intro zero
  have hVal := congrArg ZMod.val zero
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt hRange, Nat.ne_of_gt hPos] at hVal

private theorem nativeDeviceChecks_of_sourceClauses {limbs : Nat} {profile : Profile}
    {cfg : TransferConfig} (s : DeviceSlotStatement BlsG1 limbs)
    (first : DeviceAnnouncements BlsG1 TomPoint limbs cfg.reps)
    (response : DeviceResponses limbs cfg.reps) (answer : DeviceAnswer profile limbs cfg.reps cfg.bc)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens BlsG1)
    (hBits : cfg.bx = s.val.limbBits)
    (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (hConfig : cfg.Valid)
    (hCount : limbs = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    (hNonce : first.noncePoint ≠ 0)
    (hMessage : messageHash s.val.message ≠ 0)
    (hNonceX : p256XModOrder first.noncePoint ≠ 0)
    (hLink : deviceLinkClause p256_order_annihilates messageHash tomGT tomHT cfg.bx
      s.val.message first answer.2 response.link)
    (hTransfer : deviceTransferClause cfg pg.Y0 pg.Y1 tomGT tomHT
      (fun j : Fin limbs => s.val.commitments[j.val]'(by simpa only [s.property] using j.isLt))
      first answer.2 response)
    (hCurve : deviceOnCurveClause tomGT tomHT cfg.bx first answer.2 response.onCurve)
    (hSM : deviceSMClause p256_order_annihilates tomGT tomHT first answer.2 response.sm) :
    nativeDeviceChecks p256_order_annihilates messageHash pg tomGT tomHT s (⟨first, response⟩, answer) := by
  obtain ⟨statement, hLength⟩ := s
  change statement.commitments.length = limbs at hLength
  cases hLength
  exact ⟨hBits, hAllowed, hConfig, hCount, hNonce, hMessage, hNonceX, hLink, hTransfer, hCurve, hSM⟩

private theorem registeredOutput_unique {limbs coreCount L : Nat}
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {input : ByteArray}
    {registration : AnnexRequestRegistration base request}
    {x y : BbsEphOutput registration.native}
    (hx : readRegisteredBbsEphOutput base request envelope input = some ⟨registration, x⟩)
    (hy : readRegisteredBbsEphOutput base request envelope input = some ⟨registration, y⟩) :
    x = y :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hy))).2

/-- All four accepted source equation families and the original source public
    guards give the actual concrete EPH check on the unique registered reader
    result, with the original selected BBS inputs still attached. -/
theorem readRegisteredBbsEphOutput_acceptsEPH_of_source {Bls Tom : Type}
    {limbs coreCount L : Nat} {profile : Profile}
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {input : ByteArray}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (frame : CanonicalSelectedEphFrame wire)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (link : SocketLinkInputs Tom) (curve : SocketOnCurveInputs Tom)
    (transfer : SocketTransferInputs Bls Tom limbs registration.native.transfer.reps)
    (sm : SocketSMInputs Tom) (scale : (Nat × Nat) → Nat → Option (Nat × Nat))
    (messageHash : ByteArray → P256Scalar)
    (answer : DeviceAnswer profile limbs registration.native.transfer.reps registration.native.transfer.bc)
    (linkAgreement : RegisteredLinkAgreement frame tom link messageHash answer)
    (curveAgreement : RegisteredOnCurveAgreement frame tom curve answer)
    (transferAgreement : RegisteredTransferAgreement frame bls tom transfer answer)
    (smAgreement : RegisteredSMAgreement frame tom sm scale answer)
    (hPublic : SocketDevicePublicGuards transfer.cfg limbs link.representative link.nonceX)
    (hLink : tom.sourceChecks (tom.linkStatement base.transfer.bx link.tomCommitments link.hPoint link.linkedPoint)
      link.announcement link.challenge link.response)
    (hCurve : tom.sourceOnCurveChecks (tom.foldCommitments base.transfer.bx curve.tomCommitments)
      curve.first curve.challenge curve.response)
    (hTransfer : ∀ j i, bls.sourceChecks tom transfer.cfg transfer.y0 transfer.y1 (transfer.statement j i)
      (transfer.response (finProdFinEquiv (j, i))))
    (hSM : ∀ i, tom.sourceSMChecks (scale sm.noncePoint (sm.response i).alpha)
      sm.linkedPoint (sm.first i) (sm.bit i) (sm.challenge i) (sm.response i))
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
      output.bbs.statement.ctx = framePresentationHeader (octets request.nonce) base.scope.context ∧
      output.retained.retained.2.statement.val = link.message ∧
      output.retained.retained.2.wire.proof = bytes wire.plugin.proof ∧
      (∀ j, base.layout.layout.indexes (base.layout.layout.position j) = base.layout.layout.limbsSignedIndex j) ∧
      registration.native.codec.hashIn output.retained.retained.2.statement
        output.retained.retained.2.wire.first = (link.message, frame.proof.wire.tail) ∧
      link.bindingDigest = frameUint 32 answer.1.val ∧
      checkConcreteEPH messageHash base.pedersen answer output.retained.retained.2.statement
        output.retained.retained.2.wire = true := by
  let r := registration.native
  obtain ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, _, _, _, hC,
    hIndexes, hContext, hMessage, hProof, hKey, hFirst, _, _⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames registration wire frame domain hGenerators hDomain
  obtain ⟨linkOutput, hLinkRead, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLinkClause⟩ :=
    readRegisteredBbsEphOutput_link_of_source registration wire frame tom link messageHash answer linkAgreement
      hLink domain hGenerators hDomain
  obtain ⟨curveOutput, hCurveRead, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCurveClause⟩ :=
    readRegisteredBbsEphOutput_onCurve_of_source registration wire frame tom curve answer curveAgreement
      hCurve domain hGenerators hDomain
  obtain ⟨transferOutput, hTransferRead, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTransferClause⟩ :=
    readRegisteredBbsEphOutput_transfer_of_source registration wire frame bls tom transfer answer transferAgreement
      hTransfer domain hGenerators hDomain
  obtain ⟨smOutput, hSMRead, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSMClause⟩ :=
    readRegisteredBbsEphOutput_sm_of_source registration wire frame tom sm scale answer smAgreement
      hSM domain hGenerators hDomain
  rw [registeredOutput_unique hLinkRead hRead] at hLinkClause
  rw [registeredOutput_unique hCurveRead hRead] at hCurveClause
  rw [registeredOutput_unique hTransferRead hRead] at hTransferClause
  rw [registeredOutput_unique hSMRead hRead] at hSMClause
  let statement := output.retained.retained.2.statement
  let first := r.codec.nativeFirst statement output.retained.retained.2.wire.first
  have hNativeFirst := frame.nativeFirst_of_retained statement output.retained.retained.2.wire.first hMessage hFirst
  have hNonceCoordinates : p256CanonicalCoordinates first.noncePoint = some link.noncePoint := by
    change p256CanonicalCoordinates (r.codec.nativeFirst statement output.retained.retained.2.wire.first).noncePoint = _
    rw [hNativeFirst]
    exact linkAgreement.noncePoint
  have hNonceFinite : first.noncePoint ≠ 0 := by
    intro hz
    rw [hz] at hNonceCoordinates
    cases hNonceCoordinates
  have hNonceX : p256XModOrder first.noncePoint = (link.nonceX : P256Scalar) := by
    simp only [p256XModOrder, hNonceCoordinates, Option.map_some, Option.getD_some,
      SocketLinkInputs.nonceX, ZMod.natCast_mod]
  have hGuardCfg : transfer.cfg = base.transfer := transferAgreement.cfg
  have hSignedMessage : statement.val = link.message := hMessage.trans linkAgreement.message.symm
  have hHash : messageHash statement.val = (link.representative : P256Scalar) := by
    rw [hSignedMessage, linkAgreement.representative]
  let s := r.codec.nativeStatement statement base.transfer.bx
  have hNative := nativeDeviceChecks_of_sourceClauses s first output.retained.retained.2.wire.responses answer
    messageHash base.pedersen rfl (hGuardCfg ▸ hPublic.allowedBits) (hGuardCfg ▸ hPublic.validTransfer)
    (hGuardCfg ▸ hPublic.viewCount) hNonceFinite
    (hHash.symm ▸ p256Scalar_ne_zero_of_canonical hPublic.representativePositive hPublic.representativeCanonical)
    (hNonceX.symm ▸ p256Scalar_ne_zero_of_canonical hPublic.nonceXPositive hPublic.nonceXCanonical)
    hLinkClause hTransferClause hCurveClause hSMClause
  refine ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, hIndexes, hC, hContext,
    hSignedMessage, hProof, base.layout.layout.atPosition, ?_, linkAgreement.digest, ?_⟩
  · exact hKey.trans (congrArg (fun m => (m, frame.proof.wire.tail)) linkAgreement.message.symm)
  · exact (checkConcreteEPH_iff messageHash base.pedersen answer statement output.retained.retained.2.wire).mpr hNative

end DeviceBinding.AcceptedTranscript

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LinkTransport

namespace DeviceBinding.AcceptedTranscript

/-- An interpretation of the ACL2 G1 primitives on their admitted operands.
    The two source commitment generator results are mapped separately at the caller. -/
structure BlsTransferInterpretation (Source : Type) where
  add : Source → Source → Source
  mul : Source → Nat → Source
  point : Source → BlsG1
  pointAdd : ∀ a b, point (add a b) = point a + point b
  pointMul : ∀ a n, point (mul a n) = (n : BLSScalar) • point a

/-- One source transfer response and the public word at the same row. -/
structure SocketTransferResponse where
  c : Nat
  z : Nat
  s1 : Nat
  s2 : Nat

def SocketTransferResponse.toNative (z : SocketTransferResponse) : TransferResponse :=
  ⟨z.c, z.z, z.s1, z.s2⟩

namespace BlsTransferInterpretation

variable {Bls Tom : Type} (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)

def transferStatement (stm : TransferStatement Bls Tom) : TransferStatement BlsG1 TomPoint :=
  ⟨bls.point stm.D, tom.point stm.T, bls.point stm.K1, tom.point stm.K2⟩

/-- Original range tests and the two ACL2 `ep-transfer-verify` equalities. -/
def sourceChecks (cfg : TransferConfig) (Y0 Y1 : Bls)
    (stm : TransferStatement Bls Tom) (response : SocketTransferResponse) : Prop :=
  cfg.lower ≤ response.z ∧ response.z < cfg.upper ∧ response.c < cfg.challengeBound ∧
  bls.add (bls.mul Y0 response.z) (bls.mul Y1 response.s1) =
    bls.add stm.K1 (bls.mul stm.D response.c) ∧
  tom.commit response.z response.s2 = tom.add stm.K2 (tom.scale stm.T response.c)

/-- Transport both group equations under primitive agreement and keep the
    three range arguments as the same natural integers. -/
theorem transferVerify_of_sourceChecks {cfg : TransferConfig} {Y0 Y1 : Bls}
    {stm : TransferStatement Bls Tom} {response : SocketTransferResponse}
    (h : bls.sourceChecks tom cfg Y0 Y1 stm response) :
    TransferVerify cfg (bls.point Y0) (bls.point Y1) tomGT tomHT
      (bls.transferStatement tom stm) response.toNative := by
  obtain ⟨hLower, hUpper, hChallenge, hBls, hTom⟩ := h
  have blsCheck := congrArg bls.point hBls
  have tomCheck := congrArg tom.point hTom
  simp only [bls.pointAdd, bls.pointMul] at blsCheck
  simp only [TomLinkInterpretation.commit, tom.pointAdd, tom.pointScale, tom.pointGT, tom.pointHT] at tomCheck
  exact ⟨hLower, hUpper, hChallenge, blsCheck, tomCheck⟩

end BlsTransferInterpretation

/-- The selected source transfer fields in the proof's flattened row order. -/
structure SocketTransferInputs (Bls Tom : Type) (limbs reps : Nat) where
  cfg : TransferConfig
  message : ByteArray
  verifierNonce : ByteArray
  bindingDigest : Octets
  y0 : Bls
  y1 : Bls
  blsCommitment : Fin limbs → Bls
  tomCommitment : Fin limbs → Tom
  first : Fin (limbs * reps) → Bls × Tom
  response : Fin (limbs * reps) → SocketTransferResponse

def SocketTransferInputs.statement {Bls Tom : Type} {limbs reps : Nat}
    (source : SocketTransferInputs Bls Tom limbs reps) (j : Fin limbs) (i : Fin reps) :
    TransferStatement Bls Tom :=
  let first := source.first (finProdFinEquiv (j, i))
  ⟨source.blsCommitment j, source.tomCommitment j, first.1, first.2⟩

/-- The source loop's quotient and the Lean reader's flattened row select
    exactly the same limb and repetition. -/
theorem transferRowIndex {limbs reps : Nat} (j : Fin limbs) (i : Fin reps) :
    (finProdFinEquiv (j, i)).val / reps = j.val ∧
      (finProdFinEquiv (j, i)).val % reps = i.val := by
  have positive : 0 < reps := Nat.zero_lt_of_lt i.isLt
  change (i.val + reps * j.val) / reps = j.val ∧ (i.val + reps * j.val) % reps = i.val
  constructor
  · rw [Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- Exactly the `transferChecks` family of the parsed device verifier. -/
def deviceTransferClause {limbs reps bits : Nat} {profile : Profile}
    (cfg : TransferConfig) (Y0 Y1 : BlsG1) (GT HT : TomPoint) (commitment : Fin limbs → BlsG1)
    (first : DeviceAnnouncements BlsG1 TomPoint limbs reps)
    (words : ChallengeWords profile limbs reps bits) (reply : DeviceResponses limbs reps) : Prop :=
  ∀ j i, TransferVerify cfg Y0 Y1 GT HT (first.transferStatement (commitment j) j i)
    ((reply.transfer j i).response (words.transfer j i).val)

theorem ParsedDeviceVerify.deviceTransferClause {cfg : TransferConfig} {profile : Profile}
    {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
    {Y0 Y1 : BlsG1} {GT HT : TomPoint} {statement : PublicStatement BlsG1}
    {first : DeviceAnnouncements BlsG1 TomPoint statement.commitments.length cfg.reps}
    {words : ChallengeWords profile statement.commitments.length cfg.reps cfg.bc}
    {reply : DeviceResponses statement.commitments.length cfg.reps}
    (h : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg statement first words reply) :
    deviceTransferClause cfg Y0 Y1 GT HT (fun j => statement.commitments.get j) first words reply :=
  h.transferChecks

structure RegisteredTransferAgreement {Bls Tom : Type} {limbs coreCount L : Nat} {profile : Profile}
    {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
    {wire : CanonicalSelectedBbsReadback r envelope input} (frame : CanonicalSelectedEphFrame wire)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (source : SocketTransferInputs Bls Tom limbs r.transfer.reps)
    (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc) : Prop where
  cfg : source.cfg = r.transfer
  message : source.message = frame.message
  nonce : source.verifierNonce = r.nonce
  digest : source.bindingDigest = frameUint 32 answer.1.val
  y0 : bls.point source.y0 = r.pedersen.Y0
  y1 : bls.point source.y1 = r.pedersen.Y1
  statement : ∀ j i, bls.transferStatement tom (source.statement j i) =
    (frame.points.announcements.withTom frame.tom).transferStatement
      (wire.words.commitments (r.layout.layout.position j)) j i
  response : ∀ j i, (source.response (finProdFinEquiv (j, i))).toNative =
    (frame.proof.responses.transfer j i).response (answer.2.transfer j i).val

/-- For every actual source transfer invocation of the selected proof, the
    two group equations and range tests hold on the same registered output. -/
theorem readRegisteredBbsEphOutput_transfer_of_source {Bls Tom : Type} {limbs coreCount L : Nat}
    {profile : Profile} {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {input : ByteArray}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (frame : CanonicalSelectedEphFrame wire)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (source : SocketTransferInputs Bls Tom limbs registration.native.transfer.reps)
    (answer : DeviceAnswer profile limbs registration.native.transfer.reps registration.native.transfer.bc)
    (agreement : RegisteredTransferAgreement frame bls tom source answer)
    (hChecks : ∀ j i, bls.sourceChecks tom source.cfg source.y0 source.y1 (source.statement j i)
      (source.response (finProdFinEquiv (j, i))))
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
      (let stmt := registration.native.codec.nativeStatement output.retained.retained.2.statement base.transfer.bx
       deviceTransferClause base.transfer base.pedersen.Y0 base.pedersen.Y1 tomGT tomHT
        (fun j : Fin limbs => stmt.val.commitments[j.val]'(by simpa only [stmt.property] using j.isLt))
        (registration.native.codec.nativeFirst output.retained.retained.2.statement
          output.retained.retained.2.wire.first) answer.2 output.retained.retained.2.wire.responses) := by
  let r := registration.native
  obtain ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, _, _, _, hC,
    hIndexes, hContext, hMessage, hProof, hKey, hFirst, hResponses, hCommon⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames registration wire frame domain hGenerators hDomain
  let statement := output.retained.retained.2.statement
  let first := output.retained.retained.2.wire.first
  have hNativeFirst := frame.nativeFirst_of_retained statement first hMessage hFirst
  let stmt := r.codec.nativeStatement statement base.transfer.bx
  have hCommitment (j : Fin limbs) :
      stmt.val.commitments[j.val]'(by simpa only [stmt.property] using j.isLt) =
        wire.words.commitments (base.layout.layout.position j) := by
    have h := r.codec.nativeStatement_commitment statement base.transfer.bx j
    rw [List.ofFn_injective hCommon] at h
    exact h
  have hNonce : source.verifierNonce = request.nonce := agreement.nonce
  have hSigningInput : statement.val = source.message := hMessage.trans agreement.message.symm
  have hAddress := hKey.trans (congrArg (fun m => (m, frame.proof.wire.tail)) agreement.message.symm)
  refine ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, hIndexes, hC,
    ?_, hSigningInput, hProof, base.layout.layout.atPosition, hNonce, hAddress, agreement.digest, ?_⟩
  · rw [hNonce]
    exact hContext
  · change deviceTransferClause base.transfer base.pedersen.Y0 base.pedersen.Y1 tomGT tomHT
      (fun j : Fin limbs => stmt.val.commitments[j.val]'(by simpa only [stmt.property] using j.isLt))
      (r.codec.nativeFirst statement first) answer.2 output.retained.retained.2.wire.responses
    rw [hNativeFirst, hResponses]
    intro j i
    have h := bls.transferVerify_of_sourceChecks tom (hChecks j i)
    rw [agreement.cfg, agreement.y0, agreement.y1, agreement.statement j i, agreement.response j i] at h
    simp only [hCommitment j]
    exact h

end DeviceBinding.AcceptedTranscript

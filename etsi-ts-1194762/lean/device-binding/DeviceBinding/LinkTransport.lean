-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnnexRequestRegistration

namespace DeviceBinding.AcceptedTranscript

/-- The selected ACL2 point operations interpreted on their admitted Tom-256
    domain. The natural scalar is reduced modulo the Tom scalar order. -/
structure TomLinkInterpretation (Source : Type) where
  identity : Source
  add : Source → Source → Source
  sub : Source → Source → Source
  scale : Source → Nat → Source
  gt : Source
  ht : Source
  point : Source → TomPoint
  pointIdentity : ∀ a, point a = 0 ↔ a = identity
  pointAdd : ∀ a b, point (add a b) = point a + point b
  pointSub : ∀ a b, point (sub a b) = point a - point b
  pointScale : ∀ a n, point (scale a n) = (n : TomScalar) • point a
  pointGT : point gt = tomGT
  pointHT : point ht = tomHT

namespace TomLinkInterpretation

variable {Source : Type} (src : TomLinkInterpretation Source)

def commitments (c : PACommitments Source) : PACommitments TomPoint :=
  ⟨src.point c.aX, src.point c.aY, src.point c.bX, src.point c.bY, src.point c.sX, src.point c.sY⟩

def announcement (a : PAAnnouncement Source) : PAAnnouncement TomPoint :=
  ⟨src.point a.Ct, src.point a.T1, src.point a.T2, src.point a.T3, src.point a.T4, src.point a.T5,
    src.point a.T6, src.point a.U1, src.point a.U2, src.point a.U3⟩

/-- Lift the twelve exact big-endian scalar values in the source PA response. -/
def response (z : PAResponse Nat) : PAResponse TomScalar :=
  ⟨z.t, z.rt, z.f, z.rf, z.e1, z.e2, z.g, z.rg, z.e3, z.v1, z.v2, z.v3⟩

def commit (x b : Nat) : Source :=
  src.add (src.scale src.gt x) (src.scale src.ht b)

private theorem pointCommit (x b : Nat) :
    src.point (src.commit x b) = tomCommit tomGT tomHT ((x : TomScalar), (b : TomScalar)) := by
  simp only [commit, src.pointAdd, src.pointScale, src.pointGT, src.pointHT, tomCommit_apply]

/-- The eight ACL2 `ep-pa-verify` equalities and its nonidentity test.
    All operations here are on the source operands. -/
def sourceChecks (c : PACommitments Source) (a : PAAnnouncement Source) (e : Nat)
    (z : PAResponse Nat) : Prop :=
  let f1 := src.sub c.bX c.aX
  let p1 := src.sub c.bY c.aY
  let p2 := src.add (src.add c.aX c.bX) c.sX
  let f3 := src.sub c.aX c.sX
  let p3 := src.add c.aY c.sY
  a.U1 ≠ src.identity ∧
  src.commit z.t z.rt = src.add a.T1 (src.scale a.Ct e) ∧
  src.commit z.f z.rf = src.add a.T2 (src.scale f1 e) ∧
  src.add (src.scale f1 z.t) (src.scale src.ht z.e1) = src.add a.T3 (src.scale p1 e) ∧
  src.add (src.scale a.Ct z.t) (src.scale src.ht z.e2) = src.add a.T4 (src.scale p2 e) ∧
  src.commit z.g z.rg = src.add a.T5 (src.scale f3 e) ∧
  src.add (src.scale a.Ct z.g) (src.scale src.ht z.e3) = src.add a.T6 (src.scale p3 e) ∧
  src.scale src.gt z.v3 = src.add a.U3 (src.scale a.U1 e) ∧
  src.add (src.scale f1 z.v1) (src.scale src.ht z.v2) = src.add a.U2 (src.scale a.U1 e)

/-- Transport every source equality, including the two checks of U1, to the
    actual A.7.2.7.3 Lean PA predicate with no verifier-success premise. -/
theorem paVerify_of_sourceChecks {c : PACommitments Source} {a : PAAnnouncement Source} {e : Nat}
    {z : PAResponse Nat} (h : src.sourceChecks c a e z) :
    PAVerify tomGT tomHT (src.commitments c) (src.announcement a) (e : TomScalar) (response z) := by
  obtain ⟨hU1, hT1, hT2, hT3, hT4, hT5, hT6, hU3, hU2⟩ := h
  have h1 := congrArg src.point hT1
  have h2 := congrArg src.point hT2
  have h3 := congrArg src.point hT3
  have h4 := congrArg src.point hT4
  have h5 := congrArg src.point hT5
  have h6 := congrArg src.point hT6
  have h7 := congrArg src.point hU3
  have h8 := congrArg src.point hU2
  simp only [src.pointCommit, src.pointAdd, src.pointSub, src.pointScale, src.pointGT, src.pointHT]
    at h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨fun hz => hU1 ((src.pointIdentity a.U1).mp hz), h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The accumulator order is the order in `ep-fold-tom-coordinate`. -/
def foldCoordinate (src : TomLinkInterpretation Source) (bits i : Nat) (acc : Source) : List Source → Source
  | [] => acc
  | p :: rest => foldCoordinate src bits (i + 1) (src.add acc (src.scale p (2 ^ (bits * i)))) rest

def foldCommitments (bits : Nat) (points : List Source) : Source × Source :=
  let k := points.length / 2
  (src.foldCoordinate bits 0 src.identity (points.take k), src.foldCoordinate bits 0 src.identity (points.drop k))

private theorem pointFoldCoordinate (bits i : Nat) (acc : Source) (points : List Source) :
    src.point (src.foldCoordinate bits i acc points) = src.point acc + foldTomAt bits i (points.map src.point) := by
  induction points generalizing i acc with
  | nil => simp [foldCoordinate, foldTomAt]
  | cons p rest ih =>
    rw [foldCoordinate, ih, src.pointAdd, src.pointScale]
    simp only [List.map_cons, foldTomAt, add_assoc]

/-- Transport the two actual source limb folds, preserving point and limb order. -/
theorem pointFoldCommitments (bits : Nat) (points : List Source) :
    let fold := src.foldCommitments bits points
    (src.point fold.1, src.point fold.2) = foldTom bits (points.map src.point) := by
  have hIdentity := (src.pointIdentity src.identity).mpr rfl
  simp only [foldCommitments, foldTom, List.length_map, List.map_take, List.map_drop,
    pointFoldCoordinate, hIdentity, zero_add]

/-- The six original Tom commitments of the source PA link invocation. -/
def linkStatement (bits : Nat) (limbs : List Source) (H : Nat × Nat) (linked : Source × Source) :
    PACommitments Source :=
  let cq := src.foldCommitments bits limbs
  ⟨cq.1, cq.2, src.commit H.1 0, src.commit H.2 0, linked.1, linked.2⟩

/-- The source folds, zero-blinded H commitments and linked commitments map to
    exactly the six Lean verifier operands. -/
theorem commitments_linkStatement (bits : Nat) (limbs : List Source) (H : Nat × Nat) (linked : Source × Source) :
    src.commitments (src.linkStatement bits limbs H linked) =
      linkCommitments (foldTom bits (limbs.map src.point))
        (tomCommitPoint tomGT tomHT ((H.1 : TomScalar), (H.2 : TomScalar)) (0, 0))
        (src.point linked.1, src.point linked.2) := by
  rw [← src.pointFoldCommitments bits limbs]
  simp only [commitments, linkStatement, linkCommitments, tomCommitPoint, src.pointCommit, Nat.cast_zero]

end TomLinkInterpretation


/-- The selected source operands of the device proof's PA link invocation.
    The public nonce and digest are retained alongside the arithmetic inputs. -/
structure SocketLinkInputs (Source : Type) where
  message : ByteArray
  verifierNonce : ByteArray
  bindingDigest : Octets
  noncePoint : Nat × Nat
  representative : Nat
  hPoint : Nat × Nat
  tomCommitments : List Source
  linkedPoint : Source × Source
  announcement : PAAnnouncement Source
  response : PAResponse Nat
  challenge : Nat

def SocketLinkInputs.nonceX {Source : Type} (source : SocketLinkInputs Source) : Nat :=
  source.noncePoint.1 % p256Order

/-- Scaling the profile's P-256 base by the checked scalar field. -/
def linkGeneratorMultiple (scalar : P256Scalar) : P256Point :=
  let _ : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
  scalar • p256Generator

/-- The link clause of the parsed device verifier, with the original message
    and public challenge at the input boundary. -/
def deviceLinkClause {limbs reps bits : Nat} {profile : Profile}
    (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (GT HT : TomPoint) (bx : Nat)
    (message : ByteArray) (first : DeviceAnnouncements BlsG1 TomPoint limbs reps)
    (words : ChallengeWords profile limbs reps bits) (reply : PAResponse TomScalar) : Prop :=
  PAVerify GT HT (linkCommitments (foldTom bx first.limbCommitments)
    (tomCommitPoint GT HT (p256Coordinates (deviceH order (messageHash message) first.noncePoint)) (0, 0))
    first.linkedPoint) first.link (fieldChallenge words.link : TomScalar) reply

theorem ParsedDeviceVerify.deviceLinkClause {cfg : TransferConfig} {profile : Profile}
    {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
    {Y0 Y1 : BlsG1} {GT HT : TomPoint} {statement : PublicStatement BlsG1}
    {first : DeviceAnnouncements BlsG1 TomPoint statement.commitments.length cfg.reps}
    {words : ChallengeWords profile statement.commitments.length cfg.reps cfg.bc}
    {reply : DeviceResponses statement.commitments.length cfg.reps}
    (h : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg statement first words reply) :
    deviceLinkClause order messageHash GT HT cfg.bx statement.message first words reply.link :=
  h.linkCheck

/-- The primitive interpretation of the original P-256 H_pt calculation
    uses the same message representative, nonce x residue and base point. -/
def SocketLinkInputs.p256ScaleMatches {Source : Type} (source : SocketLinkInputs Source) : Prop :=
  p256Coordinates (linkGeneratorMultiple ((source.representative : P256Scalar) /
    (source.nonceX : P256Scalar))) = ((source.hPoint.1 : TomScalar), (source.hPoint.2 : TomScalar))

/-- The source link equations imply exactly the target verifier's link clause.
    The hashed message, P-256 scale result and public challenge are primitive
    agreements on the indicated original operands. -/
theorem deviceLinkClause_of_source {Source : Type} {limbs reps bits : Nat} {profile : Profile}
    (src : TomLinkInterpretation Source) (source : SocketLinkInputs Source)
    (messageHash : ByteArray → P256Scalar) (bx : Nat)
    (first : DeviceAnnouncements BlsG1 TomPoint limbs reps)
    (words : ChallengeWords profile limbs reps bits) (reply : PAResponse TomScalar)
    (hMessage : (source.representative : P256Scalar) = messageHash source.message)
    (hNonce : p256CanonicalCoordinates first.noncePoint = some source.noncePoint)
    (hScale : source.p256ScaleMatches)
    (hCommitments : source.tomCommitments.map src.point = first.limbCommitments)
    (hLinked : (src.point source.linkedPoint.1, src.point source.linkedPoint.2) = first.linkedPoint)
    (hAnn : src.announcement source.announcement = first.link)
    (hReply : TomLinkInterpretation.response source.response = reply)
    (hChallenge : source.challenge = fieldChallenge words.link)
    (hChecks : src.sourceChecks
      (src.linkStatement bx source.tomCommitments source.hPoint source.linkedPoint)
      source.announcement source.challenge source.response) :
    deviceLinkClause p256_order_annihilates messageHash tomGT tomHT bx source.message first words reply := by
  have hH : p256Coordinates (deviceH p256_order_annihilates (messageHash source.message) first.noncePoint) =
      ((source.hPoint.1 : TomScalar), (source.hPoint.2 : TomScalar)) := by
    simpa only [SocketLinkInputs.p256ScaleMatches, SocketLinkInputs.nonceX, ZMod.natCast_mod,
      linkGeneratorMultiple, deviceH, p256XModOrder, hNonce, Option.map_some, Option.getD_some, hMessage]
      using hScale
  have h := src.paVerify_of_sourceChecks hChecks
  rw [src.commitments_linkStatement, hCommitments, hLinked, hAnn, hReply, hChallenge, ← hH] at h
  exact h

/-- Correspondence of the source's retained link operands with the
    independently framed registered proof. The public nonce and digest
    retain their original bytes. -/
structure RegisteredLinkAgreement {Source : Type} {limbs L coreCount : Nat} {profile : Profile}
    {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
    {wire : CanonicalSelectedBbsReadback r envelope input} (frame : CanonicalSelectedEphFrame wire)
    (src : TomLinkInterpretation Source) (source : SocketLinkInputs Source)
    (messageHash : ByteArray → P256Scalar) (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc) : Prop where
  message : source.message = frame.message
  nonce : source.verifierNonce = r.nonce
  digest : source.bindingDigest = frameUint 32 answer.1.val
  representative : (source.representative : P256Scalar) = messageHash source.message
  noncePoint : p256CanonicalCoordinates frame.points.noncePoint = some source.noncePoint
  p256Scale : source.p256ScaleMatches
  commitments : source.tomCommitments.map src.point = List.ofFn frame.tom
  linkedPoint : (src.point source.linkedPoint.1, src.point source.linkedPoint.2) = frame.points.announcements.linkedPoint
  announcement : src.announcement source.announcement = frame.points.announcements.link
  response : TomLinkInterpretation.response source.response = frame.proof.responses.link
  challenge : source.challenge = fieldChallenge answer.2.link

/-- On the original registered output, the source link equalities imply the
    actual A.7.2.7.3 link clause. The theorem preserves the selected BBS inputs,
    their device limb positions, the exact message and the binding address. -/
theorem readRegisteredBbsEphOutput_link_of_source {Source : Type} {limbs coreCount L : Nat} {profile : Profile}
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {input : ByteArray}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (frame : CanonicalSelectedEphFrame wire)
    (src : TomLinkInterpretation Source) (source : SocketLinkInputs Source)
    (messageHash : ByteArray → P256Scalar)
    (answer : DeviceAnswer profile limbs registration.native.transfer.reps registration.native.transfer.bc)
    (agreement : RegisteredLinkAgreement frame src source messageHash answer)
    (hChecks : src.sourceChecks
      (src.linkStatement base.transfer.bx source.tomCommitments source.hPoint source.linkedPoint)
      source.announcement source.challenge source.response)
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
      source.challenge = fieldChallenge answer.2.link ∧
      deviceLinkClause p256_order_annihilates messageHash tomGT tomHT base.transfer.bx
        output.retained.retained.2.statement.val
        (registration.native.codec.nativeFirst output.retained.retained.2.statement
          output.retained.retained.2.wire.first) answer.2 output.retained.retained.2.wire.responses.link := by
  let r := registration.native
  obtain ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, _, _, _, hC,
    hIndexes, hContext, hMessage, hProof, hKey, hFirst, hResponses, hCommon⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames registration wire frame domain hGenerators hDomain
  let statement := output.retained.retained.2.statement
  let first := output.retained.retained.2.wire.first
  let core : CoreView BlsG1 L coreCount := ⟨r.layout.layout.indexes, wire.words.commitments⟩
  let fields := annexDeviceMessageFields r.layout r.nonce wire.outer frame.proof.wire
  have hCoreWords : wire.selected.credential.core.points = frameBlsCorePointWords core.commitments :=
    wire.commitments.symm.trans wire.proofCanonical.commitmentFrame
  have hFields : readMessageFields frame.message = some fields := readMessageFields_frame frame.messageFrame
  have hSelectedEnv : readSelectedCredential r.layout.credentialIndex fields.env = some wire.selected := by
    change readSelectedCredential r.layout.credentialIndex (frameEnvelope wire.outer) = _
    rw [readEnvelope_reframe wire.envelopeRead]
    exact wire.selectionRead
  have hParseFrame :=
    readConcreteParsedMessage_frame (request := r.layout) core frame.tom hFields hSelectedEnv frame.schemaWidth
      (r.width.trans (by decide)) wire.committed rfl hCoreWords frame.tomFrame
  obtain ⟨parsed, hParsed, hDecoded⟩ := retainedStatement r.layout r.nonce (readBlsG1 true) readTomCompressed
    (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed) statement
  have hParseOriginal :=
    (congrArg (readParsedMessage r.layout (readBlsG1 true) readTomCompressed) hMessage).trans hParseFrame
  have hParsedExact := Option.some.inj (hParsed.symm.trans hParseOriginal)
  have hTom : (DeviceCanonicalCodecs.Stmt.decoded r.codec statement).tom = frame.tom := by
    change (DeviceCanonicalCodecs.Stmt.decoded
      (codec r.layout r.nonce (readBlsG1 true) readTomCompressed
        (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed)) statement).tom = _
    rw [hDecoded, hParsedExact]
    rfl
  have hNativeFirst : r.codec.nativeFirst statement first = frame.points.announcements.withTom frame.tom := by
    rw [DeviceCanonicalCodecs.nativeFirst, hFirst, hTom]
  have hLimbs : (r.codec.nativeStatement statement base.transfer.bx).val.commitments =
      List.ofFn (fun j => wire.words.commitments (base.layout.layout.position j)) := by
    change List.ofFn (fun j => (DeviceCanonicalCodecs.Stmt.decoded r.codec statement).coreCommitments
      (r.layout.layout.position j)) = _
    rw [List.ofFn_injective hCommon]
    rfl
  have hNonce : source.verifierNonce = request.nonce := agreement.nonce
  have hSigningInput : statement.val = source.message := hMessage.trans agreement.message.symm
  have hAddress := hKey.trans (congrArg (fun m => (m, frame.proof.wire.tail)) agreement.message.symm)
  have hLink := deviceLinkClause_of_source src source messageHash base.transfer.bx
    (frame.points.announcements.withTom frame.tom) answer.2 frame.proof.responses.link
    agreement.representative agreement.noncePoint agreement.p256Scale agreement.commitments
    agreement.linkedPoint agreement.announcement agreement.response agreement.challenge hChecks
  refine ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, hIndexes, hC,
    ?_, hSigningInput, hProof, hLimbs, base.layout.layout.atPosition, hNonce, hAddress,
    agreement.digest, agreement.challenge, ?_⟩
  · rw [hNonce]
    exact hContext
  · change deviceLinkClause p256_order_annihilates messageHash tomGT tomHT base.transfer.bx
      statement.val (r.codec.nativeFirst statement first) answer.2 output.retained.retained.2.wire.responses.link
    rw [hSigningInput, hNativeFirst, hResponses]
    exact hLink

end DeviceBinding.AcceptedTranscript

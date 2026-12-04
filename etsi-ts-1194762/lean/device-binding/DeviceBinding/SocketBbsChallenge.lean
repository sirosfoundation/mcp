-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TransferTransport
import DeviceBinding.SocketBbsPairing
import DeviceBinding.SocketDeviceTransport

namespace DeviceBinding.AcceptedTranscript

/-- The selected CD7 original-index recomputation operands. The two sparse
    dot lists and each commitment response row retain their original order. -/
structure CD7RecomputeInputs (Source : Type) where
  Abar : Source
  Bbar : Source
  D : Source
  P1 : Source
  Q1 : Source
  Y0 : Source
  Y1 : Source
  domain : Nat
  c : Nat
  ehat : Nat
  r1hat : Nat
  r3hat : Nat
  visible : List (Source × Nat)
  hidden : List (Source × Nat)
  committed : List (Source × Nat × Nat)

structure CD7RecomputeInterpretation (Source : Type) extends BlsTransferInterpretation Source where
  identity : Source
  neg : Source → Source
  pointIdentity : point identity = 0
  pointNeg : ∀ a, point (neg a) = -point a

namespace CD7RecomputeInterpretation

variable {Source : Type} (src : CD7RecomputeInterpretation Source)

def dot (xs : List (Source × Nat)) : Source :=
  match xs with
  | [] => src.identity
  | first :: rest => rest.foldl (fun acc p => src.add acc (src.mul p.1 p.2)) (src.mul first.1 first.2)

def visibleBase (input : CD7RecomputeInputs Source) : Source :=
  src.add (src.add input.P1 (src.mul input.Q1 input.domain)) (src.dot input.visible)

def recompute (input : CD7RecomputeInputs Source) : Agm.Bbs.Commit Source where
  T1 := src.add (src.add (src.mul input.Bbar input.c) (src.mul input.Abar input.ehat))
    (src.mul input.D input.r1hat)
  T2 := src.add (src.add (src.mul (src.visibleBase input) input.c) (src.mul input.D input.r3hat))
    (src.dot input.hidden)
  Ct := input.committed.map fun row => src.add (src.add (src.mul input.Y0 row.2.1) (src.mul input.Y1 row.2.2))
    (src.neg (src.mul row.1 input.c))

def mappedTerm (p : Source × Nat) : BlsG1 × BLSScalar := (src.point p.1, p.2)

def mappedCommitment (p : Source × Nat × Nat) : BlsG1 × BLSScalar × BLSScalar :=
  (src.point p.1, p.2.1, p.2.2)

private theorem pointFold (xs : List (Source × Nat)) (acc : Source) :
    src.point (xs.foldl (fun acc p => src.add acc (src.mul p.1 p.2)) acc) =
      src.point acc + (xs.map (fun p => (p.2 : BLSScalar) • src.point p.1)).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rw [List.foldl_cons, ih, src.pointAdd, src.pointMul, List.map_cons, List.sum_cons, add_assoc]

private theorem pointDot (xs : List (Source × Nat)) :
    src.point (src.dot xs) = ((xs.map src.mappedTerm).map (fun p => p.2 • p.1)).sum := by
  cases xs with
  | nil => simp [dot, src.pointIdentity]
  | cons first rest =>
    rw [dot, src.pointFold, src.pointMul]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, mappedTerm]

private theorem sumDisclosedTerms (xs : List (BlsG1 × Option BLSScalar)) :
    ((xs.filterMap (fun p => p.2.map fun scalar => (p.1, scalar))).map (fun p => p.2 • p.1)).sum =
      (xs.map (fun p => p.2.getD 0 • p.1)).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨point, option⟩ := p
    cases option <;> simp [ih]

/-- These equalities identify decoded arithmetic operands, not computed
    first messages. Visible entries are sparse, and commitment responses use
    the position of each signed index in the undisclosed vector. -/
structure RecomputeAgreement (source : CD7RecomputeInputs Source) (target : BbsVerifierInput) : Prop where
  abar : src.point source.Abar = target.statement.Abar
  bbar : src.point source.Bbar = target.statement.Bbar
  d : src.point source.D = target.statement.D
  p1 : src.point source.P1 = target.statement.P1
  q1 : src.point source.Q1 = target.statement.Q1
  y0 : src.point source.Y0 = target.statement.Y0
  y1 : src.point source.Y1 = target.statement.Y1
  domain : source.domain = target.statement.domain.val
  c : (source.c : BLSScalar) = target.proof.c
  ehat : (source.ehat : BLSScalar) = target.proof.ehat
  r1hat : (source.r1hat : BLSScalar) = target.proof.r1hat
  r3hat : (source.r3hat : BLSScalar) = target.proof.r3hat
  visible : source.visible.map src.mappedTerm =
    (target.statement.H.zip target.statement.disclosed).filterMap (fun p => p.2.map fun scalar => (p.1, scalar))
  hidden : source.hidden.map src.mappedTerm =
    ((Agm.Bbs.undisc target.statement).zip target.proof.mhat).map
      (fun p => (target.statement.H.getD p.1 0, p.2))
  committed : source.committed.map src.mappedCommitment =
    (List.range target.statement.C.length).map fun i =>
      (target.statement.C.getD i 0,
        target.proof.mhat.getD (Agm.Bbs.posU target.statement (target.statement.cidx.getD i 0)) 0,
        target.proof.shat.getD i 0)

/-- Transport the certified CD7 recomputation on ordered source operands to the
    first message that the existing Lean BBS verifier actually hashes. -/
theorem recompute_eq_firstMsg (source : CD7RecomputeInputs Source) (target : BbsVerifierInput)
    (agreement : src.RecomputeAgreement source target) :
    let first := src.recompute source
    (⟨src.point first.T1, src.point first.T2, first.Ct.map src.point⟩ : Agm.Bbs.Commit BlsG1) =
      Agm.Bbs.firstMsg target.statement target.proof := by
  have hVisible : src.point (src.visibleBase source) = Agm.Bbs.Bv target.statement := by
    rw [visibleBase, src.pointAdd, src.pointAdd, src.pointMul, src.pointDot, agreement.visible,
      sumDisclosedTerms, agreement.p1, agreement.q1, agreement.domain, ZMod.natCast_zmod_val]
    rfl
  have hHidden : src.point (src.dot source.hidden) =
      (((Agm.Bbs.undisc target.statement).zip target.proof.mhat).map
        (fun p => p.2 • target.statement.H.getD p.1 0)).sum := by
    rw [src.pointDot, agreement.hidden, List.map_map]
    rfl
  have hT1 : src.point (src.recompute source).T1 = (Agm.Bbs.firstMsg target.statement target.proof).T1 := by
    simp only [recompute, Agm.Bbs.firstMsg, src.pointAdd, src.pointMul, agreement.abar, agreement.bbar,
      agreement.d, agreement.c, agreement.ehat, agreement.r1hat]
  have hT2 : src.point (src.recompute source).T2 = (Agm.Bbs.firstMsg target.statement target.proof).T2 := by
    simp only [recompute, Agm.Bbs.firstMsg, src.pointAdd, src.pointMul, agreement.d, agreement.c,
      agreement.r3hat, hVisible, hHidden]
  have hCt : (src.recompute source).Ct.map src.point = (Agm.Bbs.firstMsg target.statement target.proof).Ct := by
    let rowTerm := fun p : BlsG1 × BLSScalar × BLSScalar =>
      p.2.1 • target.statement.Y0 + p.2.2 • target.statement.Y1 - target.proof.c • p.1
    calc
      (src.recompute source).Ct.map src.point = (source.committed.map src.mappedCommitment).map rowTerm := by
        simp only [recompute, List.map_map, Function.comp_def, src.pointAdd, src.pointMul, src.pointNeg,
          mappedCommitment, rowTerm, sub_eq_add_neg, agreement.y0, agreement.y1, agreement.c]
      _ = (Agm.Bbs.firstMsg target.statement target.proof).Ct := by
        rw [agreement.committed, List.map_map]
        rfl
  dsimp only
  rw [hT1, hT2, hCt]

end CD7RecomputeInterpretation

/-- Non-arithmetic fields of the exact source CD7 challenge transcript. -/
structure CD7ChallengeInputs (Source : Type) where
  recompute : CD7RecomputeInputs Source
  disclosed : List (Nat × Nat)
  commitmentIndexes : List Nat
  commitments : List Source
  presentationHeader : Octets

namespace CD7RecomputeInterpretation

variable {Source : Type} (src : CD7RecomputeInterpretation Source)

/-- The successful branch of `proof-challenge-octets`: the serialized
    challenge array followed by the presentation context. -/
def challengePreimage (encode : Source → Octets) (input : CD7ChallengeInputs Source) : Octets :=
  let first := src.recompute input.recompute
  let entries := input.commitmentIndexes.zip (input.commitments.zip first.Ct)
  frameUint 8 input.disclosed.length ++
  input.disclosed.flatMap (fun p => frameUint 8 p.1 ++ frameUint 32 p.2) ++
  [input.recompute.Abar, input.recompute.Bbar, input.recompute.D, first.T1, first.T2].flatMap encode ++
  frameUint 32 input.recompute.domain ++ frameUint 8 entries.length ++
  entries.flatMap (fun p => frameUint 8 p.1 ++ encode p.2.1 ++ encode p.2.2) ++
  frameUint 8 input.presentationHeader.length ++ input.presentationHeader ++
  frameUint 8 input.commitments.length ++ input.commitments.flatMap encode

structure ChallengeAgreement (source : CD7ChallengeInputs Source) (target : BbsVerifierInput) : Prop where
  arithmetic : src.RecomputeAgreement source.recompute target
  disclosed : source.disclosed = (bbsDisclosedRecords target.statement.disclosed).map (fun p => (p.1, p.2.val))
  commitmentIndexes : source.commitmentIndexes = target.statement.cidx
  commitments : source.commitments.map src.point = target.statement.C
  presentationHeader : source.presentationHeader = target.statement.ctx

private theorem encodeFlatMap (encode : Source → Octets)
    (hEncode : ∀ point, encode point = serializeG1 (src.point point)) (points : List Source) :
    points.flatMap encode = (points.map src.point).flatMap serializeG1 := by
  induction points with
  | nil => rfl
  | cons p rest ih => simp [hEncode, ih]

private theorem frameCommitmentRows (encode : Source → Octets)
    (hEncode : ∀ point, encode point = serializeG1 (src.point point)) (indexes : List Nat)
    (commitments first : List Source) :
    (indexes.zip (commitments.zip first)).flatMap (fun p => frameUint 8 p.1 ++ encode p.2.1 ++ encode p.2.2) =
      (indexes.zip ((commitments.map src.point).zip (first.map src.point))).flatMap frameBbsCommitment := by
  induction indexes generalizing commitments first with
  | nil => rfl
  | cons i rest ih =>
    cases commitments with
    | nil => simp
    | cons p ps =>
      cases first with
      | nil => simp
      | cons f fs =>
        have hTail := ih ps fs
        simp [frameBbsCommitment, hEncode] at hTail ⊢
        exact hTail

/-- The selected source challenge bytes are the actual target verifier's hash
    input, under the canonical source G1 octet interpretation and the original
    decoded field agreements. -/
theorem challengePreimage_eq (encode : Source → Octets)
    (hEncode : ∀ point, encode point = serializeG1 (src.point point))
    (source : CD7ChallengeInputs Source) (target : BbsVerifierInput)
    (agreement : src.ChallengeAgreement source target) :
    src.challengePreimage encode source = target.challengePayload := by
  have hFirst := src.recompute_eq_firstMsg source.recompute target agreement.arithmetic
  have hT1 := congrArg Agm.Bbs.Commit.T1 hFirst
  have hT2 := congrArg Agm.Bbs.Commit.T2 hFirst
  have hCt := congrArg Agm.Bbs.Commit.Ct hFirst
  dsimp only at hT1 hT2 hCt
  have hLength : source.commitments.length = target.statement.C.length := by
    simpa only [List.length_map] using congrArg List.length agreement.commitments
  have hCtLength : (src.recompute source.recompute).Ct.length =
      (Agm.Bbs.firstMsg target.statement target.proof).Ct.length := by
    simpa only [List.length_map] using congrArg List.length hCt
  unfold challengePreimage BbsVerifierInput.challengePayload bbsChallengePayload
  dsimp only
  rw [src.frameCommitmentRows encode hEncode, src.encodeFlatMap encode hEncode,
    src.encodeFlatMap encode hEncode]
  simp only [List.map_cons, List.map_nil, hT1, hT2, hCt, hLength, hCtLength,
    agreement.arithmetic.abar, agreement.arithmetic.bbar, agreement.arithmetic.d,
    agreement.arithmetic.domain, agreement.presentationHeader, agreement.commitmentIndexes,
    agreement.commitments, agreement.disclosed, List.length_map, List.length_zip]
  simp only [List.flatMap_map]
  rfl

/-- Transport the accepted source hash equality at the exact same public
    oracle address. The hash agreement compares a primitive output only. -/
theorem challenge_of_source {source : CD7ChallengeInputs Source} {target : BbsVerifierInput}
    (encode : Source → Octets)
    (hEncode : ∀ point, encode point = serializeG1 (src.point point))
    (agreement : src.ChallengeAgreement source target)
    (sourceHash : Octets → Octets → Nat) (targetHash : BbsHashToScalar) (dst : Octets)
    (hDst : dst = bbsChallengeDst)
    (hHash : targetHash dst (src.challengePreimage encode source) =
      some (sourceHash (src.challengePreimage encode source) dst : BLSScalar))
    (hCheck : sourceHash (src.challengePreimage encode source) dst = source.recompute.c) :
    targetHash bbsChallengeDst target.challengePayload = some target.proof.c := by
  rwa [hCheck, hDst, src.challengePreimage_eq encode hEncode source target agreement,
    agreement.arithmetic.c] at hHash

end CD7RecomputeInterpretation

/-- Structural consequences of the source CD7 checks and nonzero canonical
    proof parser, on the identified target operands. -/
structure BbsVerifierInput.SourceShape (target : BbsVerifierInput) : Prop where
  generatorCount : target.statement.H.length = target.statement.disclosed.length
  messageBound : target.statement.H.length ≤ 2 ^ 64 - 2
  commitmentBound : target.statement.C.length ≤ 2 ^ 64 - 2
  committedCount : target.statement.C.length ≤ (Agm.Bbs.undisc target.statement).length
  ordered : target.statement.cidx.Pairwise (· < ·)
  challengeNonzero : target.proof.c ≠ 0
  hiddenResponseCount : target.proof.mhat.length = (Agm.Bbs.undisc target.statement).length
  commitmentIndexCount : target.statement.C.length = target.statement.cidx.length
  openingResponseCount : target.proof.shat.length = target.statement.C.length
  indicesHidden : ∀ j ∈ target.statement.cidx, j ∈ Agm.Bbs.undisc target.statement
  abarNonzero : target.statement.Abar ≠ 0
  bbarNonzero : target.statement.Bbar ≠ 0
  dNonzero : target.statement.D ≠ 0
  commitmentsNonzero : ∀ x ∈ target.statement.C, x ≠ 0
  ehatNonzero : target.proof.ehat ≠ 0
  r1hatNonzero : target.proof.r1hat ≠ 0
  r3hatNonzero : target.proof.r3hat ≠ 0
  hiddenResponsesNonzero : ∀ x ∈ target.proof.mhat, x ≠ 0
  openingResponsesNonzero : ∀ x ∈ target.proof.shat, x ≠ 0

/-- Assemble the actual BBS verifier from structural source facts, the
    transported source pairing equation and the same challenge hash call. -/
theorem BbsVerifierInput.check_of_source {SourceG1 SourceG2 SourceGT GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (target : BbsVerifierInput) (shape : target.SourceShape)
    (pairing : BlsPairingInterpretation SourceG1 SourceG2 SourceGT GT)
    (Abar Bbar : SourceG1) (issuer : SourceG2) (bp2 : BlsG2)
    (hAbar : pairing.g1 Abar = target.statement.Abar)
    (hBbar : pairing.g1 Bbar = target.statement.Bbar)
    (hIssuer : pairing.g2 issuer = target.issuer) (hBP2 : pairing.g2 pairing.sourceBP2 = bp2)
    (hPair : pairing.sourceCheck Abar Bbar issuer)
    (src : CD7RecomputeInterpretation SourceG1) (source : CD7ChallengeInputs SourceG1)
    (encode : SourceG1 → Octets)
    (hEncode : ∀ point, encode point = serializeG1 (src.point point))
    (agreement : src.ChallengeAgreement source target)
    (sourceHash : Octets → Octets → Nat) (targetHash : BbsHashToScalar) (dst : Octets)
    (hDst : dst = bbsChallengeDst)
    (hHash : targetHash dst (src.challengePreimage encode source) =
      some (sourceHash (src.challengePreimage encode source) dst : BLSScalar))
    (hChallenge : sourceHash (src.challengePreimage encode source) dst = source.recompute.c) :
    checkBbsVerifierInput pairing.pair bp2 targetHash target = true := by
  apply (checkBbsVerifierInput_iff pairing.pair bp2 targetHash target).mpr
  refine ⟨?_, src.challenge_of_source encode hEncode agreement sourceHash targetHash dst hDst hHash hChallenge⟩
  have paired := pairing.pairing_of_sourceCheck hPair
  rw [hAbar, hBbar, hIssuer, hBP2] at paired
  simp only [Agm.Bbs.fs, Agm.Bbs.checks, decide_eq_true_eq]
  exact ⟨shape.generatorCount, shape.messageBound, shape.commitmentBound, shape.committedCount, shape.ordered,
    shape.challengeNonzero, shape.hiddenResponseCount, shape.commitmentIndexCount, shape.openingResponseCount,
    shape.indicesHidden, shape.abarNonzero, shape.bbarNonzero, shape.dNonzero, shape.commitmentsNonzero,
    shape.ehatNonzero, shape.r1hatNonzero, shape.r3hatNonzero, shape.hiddenResponsesNonzero,
    shape.openingResponsesNonzero, paired⟩

/-- The selected original device check and BBS check both hold on the same
    registered reader result. The source premises are the recovered public
    guards, verifier equations, and corresponding primitive interpretations. -/
theorem readRegisteredBbsEphOutput_acceptsSelectedPair_of_source
    {Bls Tom SourceG2 SourceGT GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    {limbs coreCount L : Nat} {profile : Profile}
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {input : ByteArray}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (frame : CanonicalSelectedEphFrame wire)
    (bls : CD7RecomputeInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (link : SocketLinkInputs Tom) (curve : SocketOnCurveInputs Tom)
    (transfer : SocketTransferInputs Bls Tom limbs registration.native.transfer.reps)
    (sm : SocketSMInputs Tom) (scale : (Nat × Nat) → Nat → Option (Nat × Nat))
    (messageHash : ByteArray → P256Scalar)
    (answer : DeviceAnswer profile limbs registration.native.transfer.reps registration.native.transfer.bc)
    (linkAgreement : RegisteredLinkAgreement frame tom link messageHash answer)
    (curveAgreement : RegisteredOnCurveAgreement frame tom curve answer)
    (transferAgreement : RegisteredTransferAgreement frame bls.toBlsTransferInterpretation tom transfer answer)
    (smAgreement : RegisteredSMAgreement frame tom sm scale answer)
    (hPublic : SocketDevicePublicGuards transfer.cfg limbs link.representative link.nonceX)
    (hLink : tom.sourceChecks (tom.linkStatement base.transfer.bx link.tomCommitments link.hPoint link.linkedPoint)
      link.announcement link.challenge link.response)
    (hCurve : tom.sourceOnCurveChecks (tom.foldCommitments base.transfer.bx curve.tomCommitments)
      curve.first curve.challenge curve.response)
    (hTransfer : ∀ j i, bls.toBlsTransferInterpretation.sourceChecks tom transfer.cfg transfer.y0 transfer.y1
      (transfer.statement j i) (transfer.response (finProdFinEquiv (j, i))))
    (hSM : ∀ i, tom.sourceSMChecks (scale sm.noncePoint (sm.response i).alpha)
      sm.linkedPoint (sm.first i) (sm.bit i) (sm.challenge i) (sm.response i))
    (pairing : BlsPairingInterpretation Bls SourceG2 SourceGT GT)
    (bbs : CD7ChallengeInputs Bls) (issuer : SourceG2) (bp2 : BlsG2)
    (hBP2 : pairing.g2 pairing.sourceBP2 = bp2)
    (hPair : pairing.sourceCheck bbs.recompute.Abar bbs.recompute.Bbar issuer)
    (encode : Bls → Octets)
    (hEncode : ∀ point, encode point = serializeG1 (bls.point point))
    (sourceHash : Octets → Octets → Nat) (dst : Octets)
    (hDst : dst = bbsChallengeDst)
    (hHash : base.hashToScalar dst (bls.challengePreimage encode bbs) =
      some (sourceHash (bls.challengePreimage encode bbs) dst : BLSScalar))
    (hChallenge : sourceHash (bls.challengePreimage encode bbs) dst = bbs.recompute.c)
    (hBbs : ∀ output : BbsEphOutput registration.native,
      readRegisteredBbsEphOutput base request envelope input = some ⟨registration, output⟩ →
      output.bbs.SourceShape ∧
      pairing.g1 bbs.recompute.Abar = output.bbs.statement.Abar ∧
      pairing.g1 bbs.recompute.Bbar = output.bbs.statement.Bbar ∧
      pairing.g2 issuer = output.bbs.issuer ∧
      bls.ChallengeAgreement bbs output.bbs)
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
        output.retained.retained.2.wire = true ∧
      checkBbsVerifierInput pairing.pair bp2 base.hashToScalar output.bbs = true := by
  obtain ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hProof, hIndexes, hC, hContext,
    hMessage, hWire, hPositions, hAddress, hDigest, hEPH⟩ :=
    readRegisteredBbsEphOutput_acceptsEPH_of_source registration wire frame bls.toBlsTransferInterpretation
      tom link curve transfer sm scale messageHash answer linkAgreement curveAgreement transferAgreement smAgreement
      hPublic hLink hCurve hTransfer hSM domain hGenerators hDomain
  obtain ⟨shape, hAbar, hBbar, hBbsIssuer, agreement⟩ := hBbs output hRead
  have hBBS := output.bbs.check_of_source shape pairing bbs.recompute.Abar bbs.recompute.Bbar issuer bp2
    hAbar hBbar hBbsIssuer hBP2 hPair bls bbs encode hEncode agreement sourceHash base.hashToScalar dst
    hDst hHash hChallenge
  exact ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hProof, hIndexes, hC, hContext,
    hMessage, hWire, hPositions, hAddress, hDigest, hEPH, hBBS⟩

end DeviceBinding.AcceptedTranscript

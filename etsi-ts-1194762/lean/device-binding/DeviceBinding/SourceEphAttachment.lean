-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.P256SourceAffineTransport
import DeviceBinding.SocketDeviceTransport

namespace DeviceBinding.AcceptedTranscript

set_option maxHeartbeats 2400000

private abbrev TomWord := Fin tomOrder

/-- The parser stores `z` exactly and checks the bounds of the scalar words. -/
structure SourceEphTransferWords where
  z : Nat
  s1 : Fin blsOrder
  s2 : TomWord

/-- The integer alpha is the exact operand of the source round multiplication. -/
structure SourceEphSMWords where
  alpha : Fin p256Order
  blinds : Fin 2 → TomWord
  pa : Fin 12 → TomWord

private def sourcePA (word : Fin 12 → TomWord) : PAResponse Nat :=
  ⟨(word 0).val, (word 1).val, (word 2).val, (word 3).val, (word 4).val, (word 5).val,
    (word 6).val, (word 7).val, (word 8).val, (word 9).val, (word 10).val, (word 11).val⟩

private theorem sourcePA_exact (word : Fin 12 → TomWord) :
    preparedPAResponse (TomLinkInterpretation.response (sourcePA word)) = sourcePA word := by
  have h (i : Fin 12) : (word i).val % tomOrder = (word i).val := Nat.mod_eq_of_lt (word i).isLt
  simp [preparedPAResponse, TomLinkInterpretation.response, sourcePA, h]

private def SourceEphTransferWords.native (z : SourceEphTransferWords) : TransferPayload :=
  ⟨z.z, z.s1.val, z.s2.val⟩

private def SourceEphSMWords.source (z : SourceEphSMWords) : SocketSMResponse :=
  ⟨z.alpha.val, ((z.blinds 0).val, (z.blinds 1).val), sourcePA z.pa⟩

/-- The integer response fields and original point slices in `ep-frame-parsed-proof` order. -/
structure SourceEphProofRows (limbs reps : Nat) where
  holderNonce : Octets
  noncePoint : Octets
  tomCommitments : Octets
  transferFirst : Fin (limbs * reps) → Octets
  onCurveFirst : Octets
  linkFirst : Octets
  roundFirst : SMRound → Octets
  transfer : Fin (limbs * reps) → SourceEphTransferWords
  onCurve : Fin 8 → TomWord
  link : Fin 12 → TomWord
  sm : SMRound → SourceEphSMWords

/-- Build the wire frame from the source integers and original announcement bytes. -/
def SourceEphProofRows.frame {limbs reps : Nat} (source : SourceEphProofRows limbs reps) : EPHProofFrame limbs reps where
  holderNonce := source.holderNonce
  noncePoint := source.noncePoint
  tomCommitments := source.tomCommitments
  transferFirst := source.transferFirst
  onCurveFirst := source.onCurveFirst
  linkFirst := source.linkFirst
  roundFirst := source.roundFirst
  responses := ⟨fun j i => (source.transfer (finProdFinEquiv (j, i))).native,
    fun i => (source.onCurve i).val, TomLinkInterpretation.response (sourcePA source.link),
    fun i => (source.sm i).source.toNative⟩

/-- The actual canonical coordinates of the parsed nonce point and the
source parser's residue equation. -/
structure SourceEphNoncePoint where
  x : Fin tomOrder
  y : Fin tomOrder
  curve : ((y.val : Int) ^ 2) % (tomOrder : Int) =
      ((x.val : Int) ^ 3 - 3 * x.val + (p256BInteger : Int)) % (tomOrder : Int)

/-- Construct the point with the coordinates of the actual selected source nonce. -/
def SourceEphNoncePoint.native (source : SourceEphNoncePoint) : P256Point :=
  p256PointOfEquation (source.x.val : TomScalar) (source.y.val : TomScalar) (sec1Equation_of_residue source.curve)

theorem SourceEphNoncePoint.native_coordinates (source : SourceEphNoncePoint) :
    p256CanonicalCoordinates source.native = some (source.x.val, source.y.val) := by
  simp only [SourceEphNoncePoint.native, p256PointOfEquation, p256CanonicalCoordinates,
    ZMod.val_natCast_of_lt source.x.isLt, ZMod.val_natCast_of_lt source.y.isLt]

/-- Source challenge outputs, retaining the flattened transfer row order. -/
structure SourceEphChallengeRows (limbs reps : Nat) where
  transfer : Fin (limbs * reps) → Nat
  curve : Nat
  link : Nat
  smBit : SMRound → Nat
  smPA : SMRound → Nat

/-- Interpret the observed answers in source equation order. -/
def SourceEphChallengeRows.ofObserved {profile : Profile} {limbs reps bits : Nat}
    (words : ChallengeWords profile limbs reps bits) : SourceEphChallengeRows limbs reps where
  transfer k := let (j,i) := (finProdFinEquiv (m := limbs) (n := reps)).symm k; (words.transfer j i).val
  curve := fieldChallenge words.onCurve
  link := fieldChallenge words.link
  smBit i := (words.smBit i).toNat
  smPA := paChallenge words

/-- Typed projection of the selected ACL2 prepared tuple and the scale
results consumed by its SM checks. -/
structure SourceEphPrepared (Bls Tom : Type) (limbs reps : Nat) where
  proof : SourceEphProofRows limbs reps
  points : RetainedEphPointRows Bls Tom limbs reps
  noncePoint : SourceEphNoncePoint
  message : ByteArray
  verifierNonce : ByteArray
  innerSha : Octets
  root : Octets
  representative : Nat
  sigR : Nat
  hPoint : Nat × Nat
  challenges : SourceEphChallengeRows limbs reps
  smScale : SMRound → P256SourceCoordinates

variable {Bls Tom : Type} {limbs coreCount L : Nat} {profile : Profile}
variable {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
variable {wire : CanonicalSelectedBbsReadback r envelope input}

private def SourceEphPrepared.nativePoints (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom) : BindingTailPoints BlsG1 TomPoint limbs r.transfer.reps where
  noncePoint := source.noncePoint.native
  transfers i := (bls.point (source.points.transfer i).1, tom.point (source.points.transfer i).2)
  onCurve i := tom.point (source.points.curve i)
  link i := tom.point (source.points.link i)
  scalarMultiplication i j := tom.point (source.points.sm i j)

/-- The source reframe and byte-local point interpretations build the
canonical native proof frame. All rows use the same registered setup. -/
structure SourceEphPrepared.WireOrigin (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (wire : CanonicalSelectedBbsReadback r envelope input)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom) : Prop where
  fits : source.proof.frame.Fits r.transfer
  proof : bytes wire.plugin.proof = source.proof.frame.encode r.transfer
  message : frameDeviceMessage (annexDeviceMessageFields r.layout r.nonce wire.outer source.proof.frame.wire) =
    some source.message
  verifierNonce : source.verifierNonce = r.nonce
  schemaWidth : wire.selected.credential.core.schemaWidth = L
  nonce : source.proof.frame.wire.tail.noncePoint = frameSec1Finite source.noncePoint.x.val source.noncePoint.y.val
  commits : source.proof.frame.wire.tomCommitments = frameTomPointWords (fun j => tom.point (source.points.tomCommitment j))
  transfer : octets source.proof.frame.wire.tail.transfers =
    (List.ofFn (source.nativePoints bls tom).transfers).flatMap transferPointWord
  curve : octets source.proof.frame.wire.tail.onCurve = frameTomPointWords (source.nativePoints bls tom).onCurve
  link : octets source.proof.frame.wire.tail.link = frameTomPointWords (source.nativePoints bls tom).link
  sm : octets source.proof.frame.wire.tail.scalarMultiplication =
    (List.ofFn (source.nativePoints bls tom).scalarMultiplication).flatMap frameTomPointWords
  blsCommitment : ∀ j, bls.point (source.points.blsCommitment j) = wire.words.commitments (r.layout.layout.position j)
  generator0 : bls.point source.points.generators.1 = r.pedersen.Y0
  generator1 : bls.point source.points.generators.2 = r.pedersen.Y1

variable {source : SourceEphPrepared Bls Tom limbs r.transfer.reps}
variable {bls : BlsTransferInterpretation Bls} {tom : TomLinkInterpretation Tom}

/-- Construct a native canonical frame from this source origin, retaining
its signing message and the selected raw proof bytes. -/
def SourceEphPrepared.WireOrigin.frame (origin : source.WireOrigin wire bls tom) : CanonicalSelectedEphFrame wire where
  proof := source.proof.frame
  fits := origin.fits
  proofFrame := origin.proof
  message := source.message
  messageFrame := origin.message
  schemaWidth := origin.schemaWidth
  tom j := tom.point (source.points.tomCommitment j)
  tomFrame := origin.commits
  points := source.nativePoints bls tom
  pointFrame := ⟨⟨source.noncePoint.x.val, source.noncePoint.y.val, source.noncePoint.native_coordinates, origin.nonce⟩,
    origin.transfer, origin.curve, origin.link, origin.sm⟩

theorem SourceEphPrepared.WireOrigin.pointsAlign (origin : source.WireOrigin wire bls tom) :
    source.points.Align origin.frame bls tom :=
  ⟨origin.blsCommitment, fun _ => rfl, origin.generator0, origin.generator1,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem SourceEphPrepared.WireOrigin.nonceCoordinates (origin : source.WireOrigin wire bls tom) :
    preparedNonceCoordinates origin.frame = (source.noncePoint.x.val, source.noncePoint.y.val) := by
  have h := (preparedNonceCoordinates_eq origin.frame).symm.trans source.noncePoint.native_coordinates
  exact Option.some.inj h

/-- Facts at the original public observation and original source scale calls.
The shared observer supplies the same inner SHA, binding root and challenges. -/
structure SourceEphPrepared.PublicOrigin (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (inner : BindingDigest) (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc) : Prop where
  innerSha : source.innerSha = frameUint 32 inner.val
  root : source.root = frameUint 32 answer.1.val
  representative : source.representative = unsigned source.innerSha % p256Order
  sigR : source.sigR = source.noncePoint.x.val % p256Order
  hPoint : kestrelP256NaturalScale (p256CanonicalCoordinates p256Generator)
    ((source.representative * Nat.powMod source.sigR (p256Order - 2) p256Order) % p256Order) = some source.hPoint
  smScale : ∀ i, source.smScale i = kestrelP256NaturalScale (some (source.noncePoint.x.val, source.noncePoint.y.val))
    ((source.proof.sm i).alpha.val % p256Order)
  challenges : source.challenges = SourceEphChallengeRows.ofObserved answer.2

variable {inner : BindingDigest} {answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc}

private theorem SourceEphPrepared.PublicOrigin.representative_val (observed : source.PublicOrigin inner answer) :
    source.representative = (InnerDigestSigning.p256Representative inner).val := by
  rw [observed.representative, observed.innerSha, InnerDigestSigning.p256Representative_val]
  rw [unsigned_frameUint _ _ (by simpa only [show (256 : Nat) ^ 32 = 2 ^ 256 by decide] using inner.isLt)]

variable (source)

/-- The selected source invocation, assembled from the actual prepared fields. -/
def SourceEphPrepared.linkInputs : SocketLinkInputs Tom where
  message := source.message
  verifierNonce := source.verifierNonce
  bindingDigest := source.root
  noncePoint := (source.noncePoint.x.val, source.noncePoint.y.val)
  representative := source.representative
  hPoint := source.hPoint
  tomCommitments := List.ofFn source.points.tomCommitment
  linkedPoint := (source.points.announcements source.noncePoint.native).linkedPoint
  announcement := (source.points.announcements source.noncePoint.native).link
  response := sourcePA source.proof.link
  challenge := source.challenges.link

def SourceEphPrepared.curveInputs : SocketOnCurveInputs Tom where
  message := source.message
  verifierNonce := source.verifierNonce
  bindingDigest := source.root
  tomCommitments := List.ofFn source.points.tomCommitment
  first := (source.points.announcements source.noncePoint.native).onCurve
  response := fun i => (source.proof.onCurve i).val
  challenge := source.challenges.curve

def SourceEphPrepared.transferInputs : SocketTransferInputs Bls Tom limbs r.transfer.reps where
  cfg := r.transfer
  message := source.message
  verifierNonce := source.verifierNonce
  bindingDigest := source.root
  y0 := source.points.generators.1
  y1 := source.points.generators.2
  blsCommitment := source.points.blsCommitment
  tomCommitment := source.points.tomCommitment
  first := source.points.transfer
  response k := ⟨source.challenges.transfer k, (source.proof.transfer k).z,
    (source.proof.transfer k).s1.val, (source.proof.transfer k).s2.val⟩

def SourceEphPrepared.smInputs : SocketSMInputs Tom where
  message := source.message
  verifierNonce := source.verifierNonce
  bindingDigest := source.root
  noncePoint := (source.noncePoint.x.val, source.noncePoint.y.val)
  linkedPoint := (source.points.announcements source.noncePoint.native).linkedPoint
  first := (source.points.announcements source.noncePoint.native).sm
  response i := (source.proof.sm i).source
  bit := source.challenges.smBit
  challenge := source.challenges.smPA

/-- These are the guards and local equations checked at the actual source
fields. P-256 SM uses each scale result retained from that source round. -/
structure SourceEphPrepared.Checks (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom) : Prop where
  guards : SocketDevicePublicGuards r.transfer limbs source.representative source.sigR
  link : let l := source.linkInputs
    tom.sourceChecks (tom.linkStatement r.transfer.bx l.tomCommitments l.hPoint l.linkedPoint)
      l.announcement l.challenge l.response
  curve : let c := source.curveInputs
    tom.sourceOnCurveChecks (tom.foldCommitments r.transfer.bx c.tomCommitments) c.first c.challenge c.response
  transfer : ∀ j i, let t := source.transferInputs
    bls.sourceChecks tom t.cfg t.y0 t.y1 (t.statement j i) (t.response (finProdFinEquiv (j, i)))
  sm : ∀ i, let s := source.smInputs
    tom.sourceSMChecks (source.smScale i) s.linkedPoint (s.first i) (s.bit i) (s.challenge i) (s.response i)

variable {source}

private theorem SourceEphPrepared.WireOrigin.linkInputs_eq (origin : source.WireOrigin wire bls tom)
    (observed : source.PublicOrigin inner answer) :
    source.linkInputs = preparedLinkInputs origin.frame source.points answer
      (fun _ => InnerDigestSigning.p256Representative inner) source.hPoint := by
  unfold SourceEphPrepared.linkInputs preparedLinkInputs
  rw [origin.verifierNonce, observed.root, observed.representative_val, origin.nonceCoordinates, observed.challenges]
  have responses : preparedPAResponse origin.frame.proof.responses.link = sourcePA source.proof.link :=
    sourcePA_exact source.proof.link
  rw [responses]
  rfl

private theorem SourceEphPrepared.WireOrigin.curveInputs_eq (origin : source.WireOrigin wire bls tom)
    (observed : source.PublicOrigin inner answer) :
    source.curveInputs = preparedOnCurveInputs origin.frame source.points answer := by
  unfold SourceEphPrepared.curveInputs preparedOnCurveInputs
  rw [origin.verifierNonce, observed.root, observed.challenges]
  have exactWords : (fun i => ((source.proof.onCurve i).val : TomScalar).val) = fun i => (source.proof.onCurve i).val := by
    funext i
    exact ZMod.val_natCast_of_lt (source.proof.onCurve i).isLt
  change _ = { preparedOnCurveInputs origin.frame source.points answer with
    response := fun i => ((source.proof.onCurve i).val : TomScalar).val }
  rw [exactWords]
  rfl

private theorem SourceEphPrepared.WireOrigin.transferInputs_eq (origin : source.WireOrigin wire bls tom)
    (observed : source.PublicOrigin inner answer) :
    source.transferInputs = preparedTransferInputs origin.frame source.points answer := by
  unfold SourceEphPrepared.transferInputs preparedTransferInputs
  rw [origin.verifierNonce, observed.root, observed.challenges]
  congr 1
  funext k
  obtain ⟨j,i⟩ := (finProdFinEquiv (m := limbs) (n := r.transfer.reps)).surjective k
  subst k
  simp only [SourceEphChallengeRows.ofObserved, Equiv.symm_apply_apply, SourceEphPrepared.WireOrigin.frame,
    SourceEphProofRows.frame, SourceEphTransferWords.native,
    ZMod.val_natCast_of_lt (source.proof.transfer _).s1.isLt, ZMod.val_natCast_of_lt (source.proof.transfer _).s2.isLt]

private theorem SourceEphPrepared.WireOrigin.smInputs_eq (origin : source.WireOrigin wire bls tom)
    (observed : source.PublicOrigin inner answer) :
    source.smInputs = preparedSMInputs origin.frame source.points answer := by
  unfold SourceEphPrepared.smInputs preparedSMInputs
  rw [origin.verifierNonce, observed.root, observed.challenges, origin.nonceCoordinates]
  congr 1
  funext i
  simp only [SourceEphPrepared.WireOrigin.frame, SourceEphProofRows.frame, SourceEphSMWords.source,
    SocketSMResponse.toNative, sourcePA_exact,
    ZMod.val_natCast_of_lt (source.proof.sm i |>.blinds 0).isLt,
    ZMod.val_natCast_of_lt (source.proof.sm i |>.blinds 1).isLt]

/-- The exact source P-256 scale algorithm, where `none` represents identity. -/
def ephSourceScale (xy : Nat × Nat) (alpha : Nat) : P256SourceCoordinates :=
  kestrelP256NaturalScale (some xy) (alpha % p256Order)

/-- All four agreements concern the operands of the actual checked source
invocations, the same native frame, and the same original public replies. -/
theorem SourceEphPrepared.WireOrigin.agreements (origin : source.WireOrigin wire bls tom)
    (observed : source.PublicOrigin inner answer) (nonzero : source.sigR ≠ 0) :
    RegisteredLinkAgreement origin.frame tom source.linkInputs (fun _ => InnerDigestSigning.p256Representative inner) answer ∧
      RegisteredOnCurveAgreement origin.frame tom source.curveInputs answer ∧
      RegisteredTransferAgreement origin.frame bls tom source.transferInputs answer ∧
      RegisteredSMAgreement origin.frame tom source.smInputs ephSourceScale answer := by
  rw [origin.linkInputs_eq observed, origin.curveInputs_eq observed, origin.transferInputs_eq observed, origin.smInputs_eq observed]
  apply preparedEph_agrees origin.frame source.points answer origin.pointsAlign
  · apply kestrelP256Scale_preparedLink
    · simpa only [origin.nonceCoordinates, ← observed.sigR] using nonzero
    · simpa only [origin.nonceCoordinates, ← observed.sigR, ← observed.representative_val] using observed.hPoint
  · exact kestrelP256Scale_preparedSM origin.frame

/-- The selected source invocation implies the actual native EPH check on
its original registered reader result. The theorem preserves the proof and
message bytes and the original binding address. -/
theorem readRegisteredBbsEphOutput_acceptsEPH_of_preparedSource
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (source : SourceEphPrepared Bls Tom limbs registration.native.transfer.reps)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (origin : source.WireOrigin wire bls tom)
    (inner : BindingDigest)
    (answer : DeviceAnswer profile limbs registration.native.transfer.reps registration.native.transfer.bc)
    (observed : source.PublicOrigin inner answer)
    (checked : source.Checks (r := registration.native) bls tom)
    (domain : BLSScalar)
    (generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (domainRead : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) = some domain) :
    ∃ output : BbsEphOutput registration.native,
      readRegisteredBbsEphOutput base request envelope input = some ⟨registration, output⟩ ∧
      output.retained.retained.2.statement.val = source.message ∧
      output.retained.retained.2.wire.proof = bytes wire.plugin.proof ∧
      registration.native.codec.hashIn output.retained.retained.2.statement
        output.retained.retained.2.wire.first = (source.message, origin.frame.proof.wire.tail) ∧
      checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative inner) base.pedersen answer
        output.retained.retained.2.statement output.retained.retained.2.wire = true := by
  obtain ⟨hLink, hCurve, hTransfer, hSM⟩ := origin.agreements observed (Nat.ne_of_gt checked.guards.nonceXPositive)
  have guards : SocketDevicePublicGuards source.transferInputs.cfg limbs source.linkInputs.representative source.linkInputs.nonceX := by
    change SocketDevicePublicGuards registration.native.transfer limbs source.representative (source.noncePoint.x.val % p256Order)
    rw [← observed.sigR]
    exact checked.guards
  have smChecks (i : SMRound) :
      let s := source.smInputs
      tom.sourceSMChecks (ephSourceScale s.noncePoint (s.response i).alpha)
        s.linkedPoint (s.first i) (s.bit i) (s.challenge i) (s.response i) := by
    have check := checked.sm i
    rw [observed.smScale i] at check
    exact check
  obtain ⟨out, read, _, _, _, _, _, _, _, _, _, message, proof, _, key, _, accepts⟩ :=
    readRegisteredBbsEphOutput_acceptsEPH_of_source registration wire origin.frame bls tom
      source.linkInputs source.curveInputs source.transferInputs source.smInputs ephSourceScale
      (fun _ => InnerDigestSigning.p256Representative inner) answer hLink hCurve hTransfer hSM
      guards checked.link checked.curve checked.transfer smChecks domain generators domainRead
  exact ⟨out, read, message, proof, key, accepts⟩

end DeviceBinding.AcceptedTranscript

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalSourceSelection

namespace DeviceBinding.AcceptedTranscript

open SharedShaReplay SharedShaXmd

variable {Bls Tom E2 SourceGT GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
variable {limbs coreCount L : Nat} {profile : Profile}
variable {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}

theorem AcceptedBbsSourceProjection.limb_points
    {src : CD7RecomputeInterpretation Bls} {encode : Bls → Octets}
    {codec : CD5SourceCodecInterpretation src} {pair : BlsPairingInterpretation Bls E2 SourceGT GT}
    {issuer : E2} {table : ByteArray → BindingDigest} {credential : PresentationCredential}
    (bbs : AcceptedBbsSourceProjection src encode codec pair issuer table credential L coreCount)
    (wire : CanonicalSelectedBbsReadback r envelope input) (same : wire.credential = credential)
    (ordered : ((List.ofFn r.layout.layout.indexes).map Fin.val).Pairwise (· < ·))
    (selected : Fin limbs → Bls)
    (view : ∀ j, (List.ofFn bbs.rows.words.commitments)[
      ((List.ofFn r.layout.layout.indexes).map Fin.val).idxOf (r.layout.layout.limbsSignedIndex j).val]? =
        some (selected j)) :
    ∀ j, src.point (selected j) = wire.words.commitments (r.layout.layout.position j) := by
  subst credential
  exact wire.limbCommitment_of_original bbs.rows.words encode src.point selected bbs.original
    (fun i => codec.native _ _ (bbs.first i)) (fun i => codec.native _ _ (bbs.commitments i))
    bbs.responses bbs.openings r.width ordered view

/-- Literal byte origins of the original source EPH tuple. The limb
    word correspondence is derived from the source CD5 projection. -/
structure OriginalEphSourceFrames (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (wire : CanonicalSelectedBbsReadback r envelope input)
    (primitive : EphSourcePrimitiveInterpretation Bls Tom)
    (registered : EphSourceRegistration primitive profile limbs r.transfer r.layout.params r.pedersen) : Prop where
  fits : source.proof.frame.Fits r.transfer
  proof : bytes wire.plugin.proof = source.proof.frame.encode r.transfer
  message : frameDeviceMessage (annexDeviceMessageFields r.layout r.nonce wire.outer source.proof.frame.wire) =
    some source.message
  verifierNonce : source.verifierNonce = r.nonce
  nonce : source.proof.frame.wire.tail.noncePoint = frameSec1Finite source.noncePoint.x.val source.noncePoint.y.val
  commits : source.proof.frame.wire.tomCommitments = primitive.tomWords source.points.tomCommitment
  transfer : octets source.proof.frame.wire.tail.transfers =
    (List.ofFn source.points.transfer).flatMap primitive.transferWord
  curve : octets source.proof.frame.wire.tail.onCurve = primitive.tomWords source.points.curve
  link : octets source.proof.frame.wire.tail.link = primitive.tomWords source.points.link
  sm : octets source.proof.frame.wire.tail.scalarMultiplication =
    (List.ofFn source.points.sm).flatMap primitive.tomWords
  generators : source.points.generators = registered.generators

theorem OriginalEphSourceFrames.origin
    {source : SourceEphPrepared Bls Tom limbs r.transfer.reps} {wire : CanonicalSelectedBbsReadback r envelope input}
    {primitive : EphSourcePrimitiveInterpretation Bls Tom}
    {registered : EphSourceRegistration primitive profile limbs r.transfer r.layout.params r.pedersen}
    (frames : OriginalEphSourceFrames source wire primitive registered)
    (limbsMatch : ∀ j, primitive.bls.point (source.points.blsCommitment j) =
      wire.words.commitments (r.layout.layout.position j)) :
    source.SourceWireOrigin (r := r) wire primitive registered :=
  ⟨frames.fits, frames.proof, frames.message, frames.verifierNonce, frames.nonce, frames.commits,
    frames.transfer, frames.curve, frames.link, frames.sm,
    fun j => (primitive.blsWord _).trans (congrArg (fun p : BlsG1 => encodeBlsG1Point p.val) (limbsMatch j)),
    frames.generators⟩

/-- Exact source arithmetic over the original only-read public
    SHA and SHAKE responses. -/
structure OriginalEphPublicWords (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (profile : Profile) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) : Prop where
  innerSha : source.innerSha = frameUint 32 (table source.message).val
  root : source.root = frameUint 32 (fixedRoot table (source.message, source.proof.frame.wire.tail)).val
  representative : source.representative = unsigned source.innerSha % p256Order
  sigR : source.sigR = source.noncePoint.x.val % p256Order
  hPoint : kestrelP256NaturalScale (p256CanonicalCoordinates p256Generator)
    ((source.representative * Nat.powMod source.sigR (p256Order - 2) p256Order) % p256Order) = some source.hPoint
  smScale : ∀ i, source.smScale i = kestrelP256NaturalScale (some (source.noncePoint.x.val, source.noncePoint.y.val))
    ((source.proof.sm i).alpha.val % p256Order)
  challenges : source.challenges = SourceEphChallengeRows.ofPublicTables (fun key => table (bytes key))
    (fun key => shake (bytes key)) profile limbs r.transfer.reps r.transfer.bc
    (fixedRoot table (source.message, source.proof.frame.wire.tail))

theorem OriginalEphPublicWords.origin {source : SourceEphPrepared Bls Tom limbs r.transfer.reps}
    {table : ByteArray → BindingDigest} {shake : ByteArray → Prefix128}
    (facts : OriginalEphPublicWords (r := r) source profile table shake) (valid : r.transfer.Valid) :
    source.PublicOrigin (r := r) (table source.message)
      (fixedDeviceAnswer table shake profile limbs r.transfer.reps r.transfer.bc
        (valid.challengeMax.trans (by decide)) (source.message, source.proof.frame.wire.tail)) :=
  source.publicOrigin_of_tableWords valid table shake facts.innerSha facts.root facts.representative facts.sigR
    facts.hPoint facts.smScale facts.challenges

end DeviceBinding.AcceptedTranscript

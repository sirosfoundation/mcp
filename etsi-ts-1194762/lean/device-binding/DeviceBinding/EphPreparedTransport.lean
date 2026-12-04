-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.OnCurveTransport
import DeviceBinding.TransferTransport
import DeviceBinding.SMTransport

namespace DeviceBinding.AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- The selected source point rows at the original encoding boundary. The
remaining verifier operands are determined by the canonical frame and replies. -/
structure RetainedEphPointRows (Bls Tom : Type) (limbs reps : Nat) where
  blsCommitment : Fin limbs → Bls
  tomCommitment : Fin limbs → Tom
  generators : Bls × Bls
  transfer : Fin (limbs * reps) → Bls × Tom
  curve : Fin 9 → Tom
  link : Fin 12 → Tom
  sm : SMRound → Fin 14 → Tom

namespace RetainedEphPointRows

variable {Bls Tom : Type} {limbs reps : Nat}

/-- Reuse the canonical verifier row order when splitting the source points
into first messages. The nonce point is supplied by the canonical frame. -/
def announcements (rows : RetainedEphPointRows Bls Tom limbs reps) (K : P256Point) : DeviceAnnouncementTail Bls Tom limbs reps :=
  (⟨K, rows.transfer, rows.curve, rows.link, rows.sm⟩ : BindingTailPoints Bls Tom limbs reps).announcements

end RetainedEphPointRows

variable {Bls Tom : Type} {limbs coreCount L : Nat} {profile : Profile}
variable {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
variable {wire : CanonicalSelectedBbsReadback r envelope input}

/-- Decode agreement for the actual source point rows. This covers the two
commitment generators, the designated BBS limbs, and the original proof's
Tom and transfer point words. No scalar, nonce or reply agreements enter. -/
structure RetainedEphPointRows.Align (frame : CanonicalSelectedEphFrame wire)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (rows : RetainedEphPointRows Bls Tom limbs r.transfer.reps) : Prop where
  blsCommitment : ∀ j, bls.point (rows.blsCommitment j) = wire.words.commitments (r.layout.layout.position j)
  tomCommitment : ∀ j, tom.point (rows.tomCommitment j) = frame.tom j
  generator0 : bls.point rows.generators.1 = r.pedersen.Y0
  generator1 : bls.point rows.generators.2 = r.pedersen.Y1
  transfer : ∀ j, (bls.point (rows.transfer j).1, tom.point (rows.transfer j).2) = frame.points.transfers j
  curve : ∀ j, tom.point (rows.curve j) = frame.points.onCurve j
  link : ∀ j, tom.point (rows.link j) = frame.points.link j
  sm : ∀ i j, tom.point (rows.sm i j) = frame.points.scalarMultiplication i j

/-- The selected source point readers return the actual prepared rows on
the canonical words of the original proof. The two setup generators are
represented separately, since they are supplied by the registered setup. -/
structure RetainedEphPointRows.ReadsCanonical (frame : CanonicalSelectedEphFrame wire)
    (rows : RetainedEphPointRows Bls Tom limbs r.transfer.reps)
    (readBls : ByteArray → Option Bls) (readTom : ByteArray → Option Tom) : Prop where
  blsCommitment : ∀ j, readBls (encodeBlsG1Point (wire.words.commitments (r.layout.layout.position j)).val) =
    some (rows.blsCommitment j)
  tomCommitment : ∀ j, readTom (encodeTomCompressed (frame.tom j)) = some (rows.tomCommitment j)
  transferBls : ∀ j, readBls (encodeBlsG1Point (frame.points.transfers j).1.val) = some (rows.transfer j).1
  transferTom : ∀ j, readTom (encodeTomCompressed (frame.points.transfers j).2) = some (rows.transfer j).2
  curve : ∀ j, readTom (encodeTomCompressed (frame.points.onCurve j)) = some (rows.curve j)
  link : ∀ j, readTom (encodeTomCompressed (frame.points.link j)) = some (rows.link j)
  sm : ∀ i j, readTom (encodeTomCompressed (frame.points.scalarMultiplication i j)) = some (rows.sm i j)

/-- Byte-local interpretation of the admitted point readers gives the point
row agreement. The encodings here are the selected BBS commitment words
and the Tom and transfer words of `frame.tomFrame` and `frame.pointFrame`. -/
theorem RetainedEphPointRows.ReadsCanonical.align {frame : CanonicalSelectedEphFrame wire}
    {rows : RetainedEphPointRows Bls Tom limbs r.transfer.reps}
    {readBls : ByteArray → Option Bls} {readTom : ByteArray → Option Tom}
    (reads : rows.ReadsCanonical frame readBls readTom)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (interpretBls : ∀ b p, readBls b = some p → readBlsG1 true b = some (bls.point p))
    (interpretTom : ∀ b p, readTom b = some p → readTomCompressed b = some (tom.point p))
    (generator0 : bls.point rows.generators.1 = r.pedersen.Y0)
    (generator1 : bls.point rows.generators.2 = r.pedersen.Y1) : rows.Align frame bls tom := by
  have mappedBls (p : BlsG1) (source : Bls) (h : readBls (encodeBlsG1Point p.val) = some source) :
      bls.point source = p :=
    Option.some.inj ((interpretBls _ _ h).symm.trans (readBlsG1_encode p (fun h => by cases h)))
  have mappedTom (p : TomPoint) (source : Tom) (h : readTom (encodeTomCompressed p) = some source) :
      tom.point source = p :=
    Option.some.inj ((interpretTom _ _ h).symm.trans (readTomCompressed_encode p))
  exact ⟨fun j => mappedBls _ _ (reads.blsCommitment j), fun j => mappedTom _ _ (reads.tomCommitment j),
    generator0, generator1, fun j => Prod.ext (mappedBls _ _ (reads.transferBls j)) (mappedTom _ _ (reads.transferTom j)),
    fun j => mappedTom _ _ (reads.curve j), fun j => mappedTom _ _ (reads.link j),
    fun i j => mappedTom _ _ (reads.sm i j)⟩

variable (frame : CanonicalSelectedEphFrame wire)
variable (rows : RetainedEphPointRows Bls Tom limbs r.transfer.reps)
variable (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc)

/-- Recover exactly the original integer response, using the canonical field
representatives that were encoded by the selected frame. -/
def preparedPAResponse (z : PAResponse TomScalar) : PAResponse Nat :=
  ⟨z.t.val, z.rt.val, z.f.val, z.rf.val, z.e1.val, z.e2.val, z.g.val,
    z.rg.val, z.e3.val, z.v1.val, z.v2.val, z.v3.val⟩

@[simp] theorem preparedPAResponse_native (z : PAResponse TomScalar) :
    TomLinkInterpretation.response (preparedPAResponse z) = z := by
  cases z
  simp [TomLinkInterpretation.response, preparedPAResponse]

/-- The original canonical nonce-point coordinates are fixed by the SEC1 frame. -/
def preparedNonceCoordinates : Nat × Nat :=
  (p256CanonicalCoordinates frame.points.noncePoint).getD (0,0)

@[simp] theorem preparedNonceCoordinates_eq :
    p256CanonicalCoordinates frame.points.noncePoint = some (preparedNonceCoordinates frame) := by
  obtain ⟨x,y,h,_⟩ := frame.pointFrame.nonce
  simp [preparedNonceCoordinates,h]

/-- The selected nonce coordinates re-encode to exactly the original
compressed nonce word in the binding address. -/
theorem preparedNonceCoordinates_frame :
    frame.proof.wire.tail.noncePoint =
      frameSec1Finite (preparedNonceCoordinates frame).1 (preparedNonceCoordinates frame).2 := by
  obtain ⟨x, y, h, hWord⟩ := frame.pointFrame.nonce
  simpa only [preparedNonceCoordinates, h, Option.getD_some] using hWord

/-- The source on-curve invocation with the integers and challenge obtained
from the canonical proof and the observed field word. -/
def preparedOnCurveInputs : SocketOnCurveInputs Tom where
  message := frame.message
  verifierNonce := r.nonce
  bindingDigest := frameUint 32 answer.1.val
  tomCommitments := List.ofFn rows.tomCommitment
  first := (rows.announcements frame.points.noncePoint).onCurve
  response := fun i => (frame.proof.responses.onCurve i).val
  challenge := fieldChallenge answer.2.onCurve

/-- The source link invocation at the original message hash and nonce point.
`hPoint` is the separately interpreted source P-256 scale result. -/
def preparedLinkInputs (messageHash : ByteArray → P256Scalar) (hPoint : Nat × Nat) : SocketLinkInputs Tom where
  message := frame.message
  verifierNonce := r.nonce
  bindingDigest := frameUint 32 answer.1.val
  noncePoint := preparedNonceCoordinates frame
  representative := (messageHash frame.message).val
  hPoint := hPoint
  tomCommitments := List.ofFn rows.tomCommitment
  linkedPoint := (rows.announcements frame.points.noncePoint).linkedPoint
  announcement := (rows.announcements frame.points.noncePoint).link
  response := preparedPAResponse frame.proof.responses.link
  challenge := fieldChallenge answer.2.link

/-- The actual transfer response scalar and exact `z` are taken from the
canonical proof at the same flattened limb-major row as the public reply. -/
def preparedTransferInputs : SocketTransferInputs Bls Tom limbs r.transfer.reps where
  cfg := r.transfer
  message := frame.message
  verifierNonce := r.nonce
  bindingDigest := frameUint 32 answer.1.val
  y0 := rows.generators.1
  y1 := rows.generators.2
  blsCommitment := rows.blsCommitment
  tomCommitment := rows.tomCommitment
  first := rows.transfer
  response := fun idx =>
    let (j,i) := (finProdFinEquiv (m := limbs) (n := r.transfer.reps)).symm idx
    let z := frame.proof.responses.transfer j i
    ⟨(answer.2.transfer j i).val,z.z,z.s1.val,z.s2.val⟩

/-- The source SM invocation in the original round order. In either profile
we use the observed bit and the verifier's own PA projection. -/
def preparedSMInputs : SocketSMInputs Tom where
  message := frame.message
  verifierNonce := r.nonce
  bindingDigest := frameUint 32 answer.1.val
  noncePoint := preparedNonceCoordinates frame
  linkedPoint := (rows.announcements frame.points.noncePoint).linkedPoint
  first := (rows.announcements frame.points.noncePoint).sm
  response := fun i =>
    let z := frame.proof.responses.sm i
    ⟨z.alpha,(z.blindings.1.val,z.blindings.2.val),preparedPAResponse z.pa⟩
  bit := fun i => (answer.2.smBit i).toNat
  challenge := paChallenge answer.2

variable {bls : BlsTransferInterpretation Bls} {tom : TomLinkInterpretation Tom}

private def preparedPA {X : Type} (p : Fin 10 → X) : PAAnnouncement X :=
  ⟨p 0,p 1,p 2,p 3,p 4,p 5,p 6,p 7,p 8,p 9⟩

private theorem preparedPA_align {source : Fin 10 → Tom} {native : Fin 10 → TomPoint}
    (agrees : ∀ i, tom.point (source i) = native i) :
    tom.announcement (preparedPA source) = preparedPA native := by
  simp only [TomLinkInterpretation.announcement, preparedPA, agrees]

private theorem alignedCommitments (agrees : rows.Align frame bls tom) :
    (List.ofFn rows.tomCommitment).map tom.point = List.ofFn frame.tom := by
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext agrees.tomCommitment)

private theorem alignedLinkedPoint (agrees : rows.Align frame bls tom) :
    let p := (rows.announcements frame.points.noncePoint).linkedPoint
    (tom.point p.1,tom.point p.2) = frame.points.announcements.linkedPoint := by
  exact Prod.ext (agrees.link 0) (agrees.link 1)

/-- Shared point decode agreement suffices for all scalar and transcript fields
at the on-curve invocation. Its equation transport needs no P-256 scale. -/
theorem preparedOnCurve_agrees (agrees : rows.Align frame bls tom) :
    RegisteredOnCurveAgreement frame tom (preparedOnCurveInputs frame rows answer) answer := by
  refine ⟨rfl,rfl,rfl,alignedCommitments frame rows agrees,?_,?_,rfl⟩
  · simp only [preparedOnCurveInputs, RetainedEphPointRows.announcements, BindingTailPoints.announcements,
      TomLinkInterpretation.onCurveFirst, agrees.curve]
  · funext i
    exact ZMod.natCast_zmod_val (frame.proof.responses.onCurve i)

/-- Shared point decode agreement and the original H-point scale suffice
for all link operands. -/
theorem preparedLink_agrees (agrees : rows.Align frame bls tom)
    (messageHash : ByteArray → P256Scalar) (hPoint : Nat × Nat)
    (primitive : (preparedLinkInputs frame rows answer messageHash hPoint).p256ScaleMatches) :
    RegisteredLinkAgreement frame tom (preparedLinkInputs frame rows answer messageHash hPoint) messageHash answer := by
  refine ⟨rfl,rfl,rfl,?_,preparedNonceCoordinates_eq _,primitive,alignedCommitments frame rows agrees,
    alignedLinkedPoint frame rows agrees,?_,preparedPAResponse_native _,rfl⟩
  · exact ZMod.natCast_zmod_val (messageHash frame.message)
  · change tom.announcement (preparedPA (fun i => rows.link (i.natAdd 2))) =
      preparedPA (fun i => frame.points.link (i.natAdd 2))
    exact preparedPA_align (fun i => agrees.link _)

/-- Shared point decode agreement suffices for both group operands, the exact
ordered response integers and every selected transfer reply. -/
theorem preparedTransfer_agrees (agrees : rows.Align frame bls tom) :
    RegisteredTransferAgreement frame bls tom (preparedTransferInputs frame rows answer) answer := by
  refine ⟨rfl,rfl,rfl,rfl,agrees.generator0,agrees.generator1,?_,?_⟩
  · intro j i
    have first := agrees.transfer (finProdFinEquiv (j,i))
    simp only [BlsTransferInterpretation.transferStatement, SocketTransferInputs.statement, preparedTransferInputs,
      DeviceAnnouncements.transferStatement, DeviceAnnouncementTail.withTom, BindingTailPoints.announcements,
      agrees.blsCommitment, agrees.tomCommitment]
    rw [show bls.point (rows.transfer (finProdFinEquiv (j, i))).1 = (frame.points.transfers (finProdFinEquiv (j,i))).1
      from congrArg Prod.fst first,
      show tom.point (rows.transfer (finProdFinEquiv (j, i))).2 = (frame.points.transfers (finProdFinEquiv (j,i))).2
      from congrArg Prod.snd first]
  · intro j i
    simp only [preparedTransferInputs, Equiv.symm_apply_apply, SocketTransferResponse.toNative,
      TransferPayload.response, ZMod.natCast_zmod_val]

/-- Shared point decode agreement and the original per-round P-256 scale
suffice for all SM operands. -/
theorem preparedSM_agrees (agrees : rows.Align frame bls tom)
    (scale : (Nat × Nat) → Nat → Option (Nat × Nat))
    (primitive : ∀ i, p256CanonicalCoordinates (p256RoundMultiple frame.points.noncePoint (frame.proof.responses.sm i).alpha) =
      scale (preparedNonceCoordinates frame) (frame.proof.responses.sm i).alpha) :
    RegisteredSMAgreement frame tom (preparedSMInputs frame rows answer) scale answer := by
  refine ⟨rfl,rfl,rfl,preparedNonceCoordinates_eq _,alignedLinkedPoint frame rows agrees,?_,?_,fun _ => rfl,fun _ => rfl,primitive⟩
  · intro i
    let sourcePA := preparedPA (fun j => rows.sm i (j.natAdd 4))
    let nativePA := preparedPA (fun j => frame.points.scalarMultiplication i (j.natAdd 4))
    change tom.smFirst ⟨(rows.sm i 0, rows.sm i 1), (rows.sm i 2, rows.sm i 3), sourcePA⟩ =
      ⟨(frame.points.scalarMultiplication i 0, frame.points.scalarMultiplication i 1),
        (frame.points.scalarMultiplication i 2, frame.points.scalarMultiplication i 3), nativePA⟩
    have hPA : tom.announcement sourcePA = nativePA := preparedPA_align (fun j => agrees.sm i _)
    simp only [TomLinkInterpretation.smFirst, agrees.sm, hPA]
  · intro i
    simp only [preparedSMInputs, SocketSMResponse.toNative, preparedPAResponse_native, ZMod.natCast_zmod_val]

/-- Reuse the same decoded rows and observed challenge tuple for all four
checks. The two P-256 premises are at the original generator and nonce-point
multiplications only. -/
theorem preparedEph_agrees (agrees : rows.Align frame bls tom)
    (messageHash : ByteArray → P256Scalar) (hPoint : Nat × Nat)
    (scale : (Nat × Nat) → Nat → Option (Nat × Nat))
    (linkScale : (preparedLinkInputs frame rows answer messageHash hPoint).p256ScaleMatches)
    (smScale : ∀ i, p256CanonicalCoordinates (p256RoundMultiple frame.points.noncePoint (frame.proof.responses.sm i).alpha) =
      scale (preparedNonceCoordinates frame) (frame.proof.responses.sm i).alpha) :
    RegisteredLinkAgreement frame tom (preparedLinkInputs frame rows answer messageHash hPoint) messageHash answer ∧
      RegisteredOnCurveAgreement frame tom (preparedOnCurveInputs frame rows answer) answer ∧
      RegisteredTransferAgreement frame bls tom (preparedTransferInputs frame rows answer) answer ∧
      RegisteredSMAgreement frame tom (preparedSMInputs frame rows answer) scale answer :=
  ⟨preparedLink_agrees frame rows answer agrees messageHash hPoint linkScale,
    preparedOnCurve_agrees frame rows answer agrees, preparedTransfer_agrees frame rows answer agrees,
    preparedSM_agrees frame rows answer agrees scale smScale⟩

end DeviceBinding.AcceptedTranscript

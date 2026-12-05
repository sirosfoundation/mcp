-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnnexRequestRegistration

namespace DeviceBinding.AcceptedTranscript

set_option maxHeartbeats 1500000

private theorem nonceReframed {raw : ByteArray} {point : P256Point}
    (read : readP256Compressed raw = some point) :
    ∃ x y, p256CanonicalCoordinates point = some (x, y) ∧ raw = frameSec1Finite x y := by
  obtain ⟨tag, word, y, input, width, tags, _, _, parity, coords⟩ := readP256Compressed_sound read
  have framed : frameUint 32 (unsigned word) = word := by rw [← width, frameUint_unsigned]
  have finiteTag : UInt8.ofNat (2 + y % 2) = tag := by
    rcases tags with rfl | rfl <;> rw [parity] <;> decide
  refine ⟨unsigned word, y, coords, ?_⟩
  rw [frameSec1Finite, finiteTag, framed, ← input, bytes_octets]

private theorem tomRead_reframed {n : Nat} {raw : Octets} {points : Fin n → TomPoint}
    (read : readVector (fun b => readTomCompressed (bytes b)) 33 n raw = some points) :
    frameTomPointWords points = raw := by
  unfold frameTomPointWords
  apply readVector_reencode _ _ _ read
  intro b point h
  have original := readTomCompressed_canonical h
  change octets (encodeTomCompressed point) = b
  simpa only [bytes, octets, List.toList_toArray] using congrArg octets original

private theorem transferRead_reframed {raw : Octets} {point : BlsG1 × TomPoint}
    (read : readTransferAnnouncement (readBlsG1 true) readTomCompressed raw = some point) :
    transferPointWord point = raw := by
  obtain ⟨left, hLeft, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨right, hRight, heq⟩ := Option.bind_eq_some_iff.mp rest
  cases heq
  have wordBls : octets (encodeBlsG1Point left.val) = raw.take 48 := by
    simpa only [bytes, octets, List.toList_toArray] using congrArg octets (readBlsG1_checked hLeft).1
  have wordTom : octets (encodeTomCompressed right) = raw.drop 48 := by
    simpa only [bytes, octets, List.toList_toArray] using congrArg octets (readTomCompressed_canonical hRight)
  change octets (encodeBlsG1Point left.val) ++ octets (encodeTomCompressed right) = raw
  rw [wordBls, wordTom, List.take_append_drop]

/-- All five native tail parsers recover point rows whose fixed encodings
    are exactly the original retained words in their original order. -/
theorem readBindingTailPoints_reframed {limbs reps : Nat} {tail : DeviceBindingTailBytes}
    {points : BindingTailPoints BlsG1 TomPoint limbs reps}
    (read : readBindingTailPoints readP256Compressed (readBlsG1 true) readTomCompressed tail =
      some points) :
    ConcreteBindingTailFrame points tail := by
  obtain ⟨_, nonce, transfer, curve, link, sm⟩ := readBindingTailPoints_provenance read
  exact ⟨nonceReframed nonce, (readVector_reencode _ _ (fun _ _ h => transferRead_reframed h) transfer).symm,
    (tomRead_reframed curve).symm, (tomRead_reframed link).symm,
    (readVector_reencode _ _ (fun _ _ h => tomRead_reframed h) sm).symm⟩

variable {limbs coreCount L : Nat}
variable {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}

/-- Native readback of the EPH at the physically selected registered
    plugin. The nonce and existing envelope come directly from the request
    and selected credential, and the message is emitted by their framer. -/
structure PhysicalSelectedEphFields (limbs reps : Nat) where
  wire : WireEPH limbs reps
  tom : Fin limbs → TomPoint
  points : BindingTailPoints BlsG1 TomPoint limbs reps
  message : ByteArray

def readPhysicalSelectedEph (wire : CanonicalSelectedBbsReadback r envelope input) :
    Option (PhysicalSelectedEphFields limbs r.transfer.reps) := do
  if wire.selected.credential.core.schemaWidth ≠ L then none else
    let proof ← readEPH limbs r.transfer (bytes wire.plugin.proof)
    let tom ← readVector (fun b => readTomCompressed (bytes b)) 33 limbs proof.tomCommitments
    let points ← readBindingTailPoints readP256Compressed (readBlsG1 true) readTomCompressed proof.tail
    let message ← frameDeviceMessage (annexDeviceMessageFields r.layout r.nonce wire.outer proof)
    pure ⟨proof, tom, points, message⟩

/-- Construct the selected frame solely from the successful physical read.
    The original proof wire, reconstructed signing message, and decoded
    point rows all come from that one execution. -/
theorem readPhysicalSelectedEph_frames {wire : CanonicalSelectedBbsReadback r envelope input}
    {out : PhysicalSelectedEphFields limbs r.transfer.reps}
    (read : readPhysicalSelectedEph wire = some out) :
    ∃ frame : CanonicalSelectedEphFrame wire, frame.proof.wire = out.wire ∧
      frame.tom = out.tom ∧ frame.points = out.points ∧ frame.message = out.message := by
  unfold readPhysicalSelectedEph at read
  split at read
  next => cases read
  next width =>
    obtain ⟨proof, hProof, rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tom, hTom, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨points, hPoints, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨message, hMessage, result⟩ := Option.bind_eq_some_iff.mp rest
    cases result
    obtain ⟨frame, fits, exactProof, same⟩ := readEPH_reframed hProof
    have messageFrame : frameDeviceMessage (annexDeviceMessageFields r.layout r.nonce wire.outer frame.wire) =
        some message := same ▸ hMessage
    have tomFrame : frame.wire.tomCommitments = frameTomPointWords tom := by
      rw [same]
      exact (tomRead_reframed hTom).symm
    have pointFrame : ConcreteBindingTailFrame points frame.wire.tail := same ▸ readBindingTailPoints_reframed hPoints
    exact ⟨⟨frame, fits, exactProof.symm, message, messageFrame, not_ne_iff.mp width, tom, tomFrame,
      points, pointFrame⟩, same, rfl, rfl, rfl⟩

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.readBindingTailPoints_reframed
#print axioms DeviceBinding.AcceptedTranscript.readPhysicalSelectedEph_frames

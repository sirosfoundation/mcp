-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2DeviceContext

/-! # A PS-context port for the canonical device reader

This local interoperability test has its own fixed typed context.
The context prefix is followed by the ordered compressed commitments.
It neither parses a BBS credential nor defines a PS credential format.
The device statement itself still goes through the actual message,
point and tail readers. -/

namespace DeviceBinding.PSFour.Typed

open Socket AcceptedTranscript AcceptedTranscript.G2 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {N limbs reps : ℕ} (req : FixedDeviceRequest limbs N) (context : Octets)
    (points : Fin N → BlsG1) (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt)

def header := octets "PS typed port/1".toUTF8 ++ context

def envelope := header context ++ frameBlsCorePointWords points

def fields : MessageFields :=
  ⟨octets "ecdsa-pop/1".toUTF8,req.pluginIndex,octets req.attributeName,octets req.params,
    envelope context points, frameTomPointWords T,octets req.nonce,frameUint 32 salt.val⟩

def parse (raw : ByteArray) : Option (DecodedDeviceMessage BlsG1 TomPoint limbs N) := do
  let m ← readMessageFields raw
  let h := header context
  if m.env.take h.length ≠ h then none else
    let d ← readVector (fun word => readBlsG1 true (bytes word)) 48 N (m.env.drop h.length)
    let u ← readVector (fun word => readTomCompressed (bytes word)) 33 limbs m.tom
    pure ⟨bytes m.pluginId,m.pluginIndex,bytes m.attributeName,bytes m.params,bytes m.env,
      bytes m.nonce,bytes m.nh,d,u⟩

def codec : DeviceCanonicalCodecs BlsG1 TomPoint limbs reps N where
  request := req
  readMessage := parse context
  readTail := readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed

theorem readPoints :
    readVector (fun word => readBlsG1 true (bytes word)) 48 N (frameBlsCorePointWords points) =
      some points := by
  refine @readVector_frame BlsG1 (fun word => readBlsG1 true (bytes word)) 48 N
    (fun p => octets (encodeBlsG1Point p.val)) points
    (fun i => encodeBlsG1Point_length (points i).val) ?_
  intro i
  simpa only [bytes_octets] using readBlsG1_encode (points i) (fun h => by cases h)

theorem readTom :
    readVector (fun word => readTomCompressed (bytes word)) 33 limbs (frameTomPointWords T) =
      some T := by
  refine @readVector_frame TomPoint (fun word => readTomCompressed (bytes word)) 33 limbs
    (fun p => octets (encodeTomCompressed p)) T ?_ ?_
  · intro i
    cases T i with
    | zero => rfl
    | some x y h =>
      simp [encodeTomCompressed,tomCanonicalCoordinates,bytes,octets,frameUint_length]
  · intro i
    simpa only [bytes_octets] using readTomCompressed_encode (T i)

def decoded : DecodedDeviceMessage BlsG1 TomPoint limbs N :=
  ⟨"ecdsa-pop/1".toUTF8,req.pluginIndex,req.attributeName,req.params,bytes (envelope context points),
    req.nonce,bytes (frameUint 32 salt.val),points,T⟩

theorem decode {raw : ByteArray} (h : frameDeviceMessage (fields req context points T salt) = some raw) :
    (codec (reps := reps) req context).decodeMessage raw = some (decoded req context points T salt) := by
  have hr : parse (limbs := limbs) (N := N) context raw = some (decoded req context points T salt) := by
    simp [parse,readMessageFields_frame h,fields,envelope,readPoints,readTom,bytes_octets,decoded]
  simp [DeviceCanonicalCodecs.decodeMessage,codec,hr,decoded]

theorem tail (a : DeviceAnnouncements BlsG1 TomPoint limbs reps)
    (r : DeviceResponses limbs reps) (nz : a.noncePoint ≠ 0) :
    (codec (reps := reps) req context).readTail (frameDeviceProof salt a r).wire.tail =
      some a.bindingTail := by
  change (readBindingTailPoints readP256Compressed (readBlsG1 true) readTomCompressed
    (frameDeviceProof salt a r).wire.tail).map
      (BindingTailPoints.announcements (limbs := limbs) (reps := reps)) = _
  rw [readBindingTailPoints_frame _ (frameDeviceProof_tail salt a r nz)]
  simp

end DeviceBinding.PSFour.Typed

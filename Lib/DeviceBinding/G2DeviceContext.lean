-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2DeviceWire
import DeviceBinding.G2RegisteredWire

/-! # The registered device prover's public input -/

namespace DeviceBinding.AcceptedTranscript.G2

open SharedBitLocalPrivacy SharedBitWirePrivacy

set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000

variable {limbs coreCount L k : Nat} {base : BbsEphRequest limbs coreCount L}
variable {date : DateRangePortConfig coreCount} {pm : PolynomialPseudonymPortConfig coreCount k}

/-- The actual device message fields use the registered request and the same
credential envelope formed before the scalar and device challenges. -/
def RegisteredFrameContext.deviceMessageFields (ctx : RegisteredFrameContext base date pm)
    (points : Fin coreCount → BlsG1) (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt) : MessageFields :=
  ⟨octets "ecdsa-pop/1".toUTF8, base.layout.pluginIndex, octets base.layout.attributeName,
    octets base.layout.params, ctx.envelope points, frameTomPointWords T,
    octets ctx.request.nonce, frameUint 32 salt.val⟩

/-- The selected EPH row reframes the same device signing message. -/
theorem RegisteredFrameContext.deviceMessageFields_of_proof (ctx : RegisteredFrameContext base date pm)
    (points : Fin coreCount → BlsG1) (salt : DeviceSignatureSalt) {reps : Nat}
    (first : DeviceAnnouncements BlsG1 TomPoint limbs reps) (response : DeviceResponses limbs reps) :
    annexDeviceMessageFields base.layout ctx.request.nonce (ctx.outer points)
      (frameDeviceProof salt first response).wire = ctx.deviceMessageFields points first.tom salt := rfl

/-- Supply the registered frame from the actual typed proof, its finite nonce
point and the public message framing at that same request. -/
def RegisteredFrameContext.deviceFrame (ctx : RegisteredFrameContext base date pm)
    (points : Fin coreCount → BlsG1) (salt : DeviceSignatureSalt)
    (first : DeviceAnnouncements BlsG1 TomPoint limbs base.transfer.reps)
    (response : DeviceResponses limbs base.transfer.reps) (message : ByteArray)
    (fits : (frameDeviceProof salt first response).Fits base.transfer) (hK : first.noncePoint ≠ 0)
    (framed : frameDeviceMessage (ctx.deviceMessageFields points first.tom salt) = some message) :
    RegisteredDeviceFrame ctx points (frameDeviceProof salt first response) where
  fits := fits
  message := message
  messageFrame := (congrArg frameDeviceMessage (ctx.deviceMessageFields_of_proof points salt first response)).trans framed
  tom := first.tom
  tomFrame := rfl
  first := deviceTailPoints first
  firstFrame := frameDeviceProof_tail salt first response hK

private def blankChallenge (n : Nat) (cfg : TransferConfig) : ChallengeWords .sharedBit n cfg.reps cfg.bc :=
  ⟨fun _ _ => ⟨0, Nat.pow_pos (by decide)⟩, 0, 0, fun _ => false, ()⟩

/-- The producer sees the original core commitment list at the registered EV-3
positions. Its message includes the same envelope and request nonce used by
all four verifier slots. -/
def RegisteredFrameContext.deviceContext (ctx : RegisteredFrameContext base date pm)
    (points : Fin coreCount → BlsG1) (cap sets : Nat) (digest : ByteArray → BindingDigest) :
    Context BlsG1 TomPoint base.transfer :=
  let D := List.ofFn (points ∘ base.layout.layout.position)
  let hLen : D.length = limbs := List.length_ofFn
  { Y0 := base.pedersen.Y0
    Y1 := base.pedersen.Y1
    GT := tomGT
    HT := tomHT
    stmt := ⟨base.transfer.bx, D, ByteArray.empty⟩
    cap := cap
    sets := sets
    message := fun T salt => (frameDeviceMessage (ctx.deviceMessageFields points (T ∘ Fin.cast hLen.symm) salt)).getD
      ByteArray.empty
    digest := digest
    tape := fun _ _ _ _ => blankChallenge D.length base.transfer
    fallback := blankChallenge D.length base.transfer }

/-- The context has exactly the registered number of device limbs. -/
theorem RegisteredFrameContext.deviceContext_length (ctx : RegisteredFrameContext base date pm)
    (points : Fin coreCount → BlsG1) (cap sets : Nat) (digest : ByteArray → BindingDigest) :
    (ctx.deviceContext points cap sets digest).stmt.commitments.length = limbs := List.length_ofFn

/-- Reading a limb from the prover's statement selects the same registered
EV-3 core point read by the actual device verifier. -/
theorem RegisteredFrameContext.deviceContext_commitment (ctx : RegisteredFrameContext base date pm)
    (points : Fin coreCount → BlsG1) (cap sets : Nat) (digest : ByteArray → BindingDigest)
    (j : Fin (ctx.deviceContext points cap sets digest).stmt.commitments.length) :
    (ctx.deviceContext points cap sets digest).stmt.commitments.get j =
      points (base.layout.layout.position (Fin.cast (ctx.deviceContext_length points cap sets digest) j)) := by
  exact List.get_ofFn _ _

/-- A successful frame uses the same device signing preimage as the prover's
message construction, with the original selected envelope and request. -/
theorem RegisteredFrameContext.deviceContext_message (ctx : RegisteredFrameContext base date pm)
    (points : Fin coreCount → BlsG1) (cap sets : Nat) (digest : ByteArray → BindingDigest)
    (T : Fin (ctx.deviceContext points cap sets digest).stmt.commitments.length → TomPoint)
    (salt : DeviceSignatureSalt) (message : ByteArray)
    (h : frameDeviceMessage (ctx.deviceMessageFields points
      (T ∘ Fin.cast (ctx.deviceContext_length points cap sets digest).symm) salt) = some message) :
    (ctx.deviceContext points cap sets digest).message T salt = message := by
  change (frameDeviceMessage (ctx.deviceMessageFields points
    (T ∘ Fin.cast (ctx.deviceContext_length points cap sets digest).symm) salt)).getD ByteArray.empty = message
  rw [h]
  rfl

/-- The nonce-indexed G9 device decoder obtains exactly the statement prepared
from the holder's core points once readback supplies those original points and
signed message. -/
theorem RegisteredFrameContext.deviceContext_nativeStatement (ctx : RegisteredFrameContext base date pm)
    (points : Fin coreCount → BlsG1) (cap sets : Nat) (digest : ByteArray → BindingDigest)
    (T : Fin (ctx.deviceContext points cap sets digest).stmt.commitments.length → TomPoint)
    (salt : DeviceSignatureSalt) (s : (G9.deviceCodec base).Stmt)
    (hPoints : (DeviceCanonicalCodecs.Stmt.decoded (G9.deviceCodec base) s).coreCommitments = points)
    (hMessage : s.val = (ctx.deviceContext points cap sets digest).message T salt) :
    ((G9.deviceCodec base).nativeStatement s base.transfer.bx).val =
      statementAt (ctx.deviceContext points cap sets digest) T salt := by
  change PublicStatement.mk base.transfer.bx
    (List.ofFn ((DeviceCanonicalCodecs.Stmt.decoded (G9.deviceCodec base) s).coreCommitments ∘
      base.layout.layout.position)) s.val = _
  rw [hPoints, hMessage]
  rfl

/-- The selected mixed answer makes the original concrete non-batched EPH
check return true after the registered reader recovers the proof fields. -/
theorem checkConcreteEPH_of_acceptedView {cfg : TransferConfig} (C : Context BlsG1 TomPoint cfg)
    {T : Fin C.stmt.commitments.length → TomPoint} {salt : DeviceSignatureSalt} {K : P256Point}
    {tr : TransferSelectionView BlsG1 TomPoint} {body : BodyView TomPoint} {transfers : List TransferPayload}
    (reply : MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc)
    (ok : AcceptedView C T salt K tr transfers body reply.2.2)
    {request : RegisteredRequest C.stmt.commitments.length coreCount L} {nonce : ByteArray}
    (s : (concreteBindingCodec (reps := cfg.reps) request nonce).Stmt)
    (wire : CheckedEPH cfg request nonce (readBlsG1 true) readTomCompressed s)
    (hGT : C.GT = tomGT) (hHT : C.HT = tomHT)
    (hStatement : ((concreteBindingCodec (reps := cfg.reps) request nonce).nativeStatement s cfg.bx).val =
      statementAt C T salt)
    (hFirst : (concreteBindingCodec (reps := cfg.reps) request nonce).nativeFirst s wire.first = ok.first)
    (hResponse : wire.responses = ok.response) :
    checkConcreteEPH (deviceSignatureRepresentative ∘ C.digest) ⟨C.Y0, C.Y1⟩ reply.2 s wire = true := by
  apply (checkConcreteEPH_iff (deviceSignatureRepresentative ∘ C.digest) ⟨C.Y0, C.Y1⟩ reply.2 s wire).mpr
  rw [hFirst, hResponse, ← hGT, ← hHT]
  exact nativeChecks_of_acceptedView C reply ok _ hStatement

/-- The device slot of the canonical G9 verifier accepts the entire cached
mixed tuple. The reader supplies the original statement and first message. -/
theorem compactFS_of_acceptedView {cfg : TransferConfig} (C : Context BlsG1 TomPoint cfg)
    {T : Fin C.stmt.commitments.length → TomPoint} {salt : DeviceSignatureSalt} {K : P256Point}
    {tr : TransferSelectionView BlsG1 TomPoint} {body : BodyView TomPoint} {transfers : List TransferPayload}
    (reply : MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc)
    (ok : AcceptedView C T salt K tr transfers body reply.2.2)
    (parser : DeviceCanonicalCodecs BlsG1 TomPoint C.stmt.commitments.length cfg.reps coreCount)
    (s : parser.Stmt) (f : parser.First)
    (hStatement : (parser.nativeStatement s cfg.bx).val = statementAt C T salt)
    (hFirst : parser.nativeFirst s f = ok.first) :
    (parser.compactFS p256_order_annihilates (deviceSignatureRepresentative ∘ C.digest) ⟨C.Y0, C.Y1⟩ C.GT C.HT).accepts
      s (⟨f, ok.response, reply⟩ : parser.CompactProof (profile := .sharedBit)) reply = true := by
  classical
  change (decide (nativeDeviceChecks p256_order_annihilates (deviceSignatureRepresentative ∘ C.digest)
    ⟨C.Y0, C.Y1⟩ C.GT C.HT (parser.nativeStatement s cfg.bx) (⟨parser.nativeFirst s f, ok.response⟩, reply.2)) &&
      decide (reply = reply)) = true
  rw [hFirst]
  simp [nativeChecks_of_acceptedView C reply ok _ hStatement]

end DeviceBinding.AcceptedTranscript.G2

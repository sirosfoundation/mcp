-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourTypedTail

/-! # The registered device answers a PS-context-specific message

A successful shared-bit view gives exactly the statement, first message,
responses and cached address consumed by the device verifier. Its
challenge reply and original K are retained. The transport is solely
between the selected length and the registered limb count. -/

namespace DeviceBinding.PSFour.Typed

open Socket AcceptedTranscript AcceptedTranscript.G2 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {N limbs reps : ℕ} (req : FixedDeviceRequest limbs N) (context : Octets)
    (points : Fin N → BlsG1) (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt)

open SharedBitLocalPrivacy SharedBitFSPrivacy SharedBitWirePrivacy
variable {cfg : TransferConfig} (C : Context BlsG1 TomPoint cfg)
    (n : PluginNonce) (U : Fin C.stmt.commitments.length → TomPoint)
    {K : P256Point} {tr : TransferSelectionView BlsG1 TomPoint}
    {body : BodyView TomPoint} {xs : List TransferPayload}
local notation "R" => installed (reps := cfg.reps) req context

theorem release (hlen : C.stmt.commitments.length = limbs)
    (fr : frameAt req context points (U ∘ Fin.cast hlen.symm) salt n =
      some (C.message U salt))
    (commit : C.stmt.commitments = List.ofFn (points ∘ req.corePosition))
    (bits : C.stmt.limbBits = cfg.bx)
    (a : MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc) (v : AcceptedView C U salt K tr xs body a.2.2) :
    ∃ (s : (R).Stmt) (f : (R).First),
      s.val = C.message U salt ∧
      nonceAt req context s = some n.val ∧
      (DeviceCanonicalCodecs.Stmt.decoded R s).coreCommitments = points ∧
      (DeviceCanonicalCodecs.Stmt.decoded R s).env = bytes (envelope context points) ∧
      ((R).nativeFirst s f).noncePoint = K ∧
      (R).mixedHashIn s f = .inr (C.message U salt,
        (frameDeviceProof salt v.first v.response).wire.tail) ∧
      let answer := cast (congrArg (fun m => MixedChallenge .sharedBit m cfg.reps cfg.bc) hlen) a
      let response := cast (congrArg (fun m => DeviceResponses m cfg.reps) hlen) v.response
      ((R).compactFS p256_order_annihilates (deviceSignatureRepresentative ∘ C.digest)
        ⟨C.Y0,C.Y1⟩ C.GT C.HT).accepts s ⟨f,response,answer⟩ answer = true := by
  subst limbs
  have frm : frameAt req context points v.first.tom salt n = some (C.message U salt) := by
    rw [v.tom]
    exact fr
  let s := statement (reps := cfg.reps) req context points v.first.tom salt n frm
  let f := first req context salt v.first v.response v.verifies.noncePointFinite
  obtain ⟨read,hn⟩ := actual (reps := cfg.reps) req context points v.first.tom salt n frm
  have same := restored req context points salt n v.first v.response v.verifies.noncePointFinite frm
  refine ⟨s,f,rfl,hn,congrArg DecodedDeviceMessage.coreCommitments read,
    congrArg DecodedDeviceMessage.env read,?_,rfl,?_⟩
  · exact (congrArg DeviceAnnouncements.noncePoint same).trans v.noncePoint
  · refine compactFS_of_acceptedView C a v _ s f ?_ same
    rw [show s = statement req context points v.first.tom salt n frm from rfl,
      statement_read]
    unfold statementAt
    exact congrArg₂ (fun bx ps => PublicStatement.mk bx ps (C.message U salt)) bits.symm commit.symm

end DeviceBinding.PSFour.Typed

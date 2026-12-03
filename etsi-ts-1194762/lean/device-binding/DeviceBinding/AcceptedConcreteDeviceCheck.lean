-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedConcreteWire
import DeviceBinding.ExecutableCompact

namespace DeviceBinding.AcceptedTranscript

open Socket

variable {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {request : RegisteredRequest limbs coreCount L} {nonce : ByteArray}

local notation "codecAt" => concreteBindingCodec (reps := cfg.reps) request nonce

private def readNativeInputs (statement : (codecAt).Stmt) (first : (codecAt).First) :
    Option (DeviceSlotStatement BlsG1 limbs × DeviceAnnouncements BlsG1 TomPoint limbs cfg.reps) := do
  let msg ← (codecAt).decodeMessage statement.val
  let tail ← (codecAt).readTail first.val
  let commitments := List.ofFn fun j => msg.coreCommitments ((codecAt).request.corePosition j)
  pure (⟨⟨cfg.bx, commitments, statement.val⟩, List.length_ofFn⟩, tail.withTom msg.tom)

private theorem readNativeInputs_exact (statement : (codecAt).Stmt) (first : (codecAt).First) :
    readNativeInputs statement first = some ((codecAt).nativeStatement statement cfg.bx,
      (codecAt).nativeFirst statement first) := by
  unfold readNativeInputs
  rw [(codecAt).stmt_decodes statement, (codecAt).first_decodes first]
  rfl

/-- Run the existing typed device equations on the original retained proof,
    using the Annex curve generators and the supplied message hash and challenge words. -/
def checkConcreteEPH (messageHash : ByteArray → P256Scalar) (pg : PedGens BlsG1)
    (answer : DeviceAnswer profile limbs cfg.reps cfg.bc) (statement : (codecAt).Stmt)
    (wire : CheckedEPH cfg request nonce (readBlsG1 true) readTomCompressed statement) : Bool :=
  match readNativeInputs statement wire.first with
  | none => false
  | some (s, first) => @decide _ (nativeDeviceChecksDecision p256_order_annihilates
      messageHash pg tomGT tomHT s (⟨first, wire.responses⟩, answer))

/-- The executable check uses the same statement, first messages, responses
    and challenge words as the native authentication verifier. -/
theorem checkConcreteEPH_iff (messageHash : ByteArray → P256Scalar) (pg : PedGens BlsG1)
    (answer : DeviceAnswer profile limbs cfg.reps cfg.bc) (statement : (codecAt).Stmt)
    (wire : CheckedEPH cfg request nonce (readBlsG1 true) readTomCompressed statement) :
    checkConcreteEPH messageHash pg answer statement wire = true ↔
      nativeDeviceChecks p256_order_annihilates messageHash pg tomGT tomHT
        ((codecAt).nativeStatement statement cfg.bx)
        (⟨(codecAt).nativeFirst statement wire.first, wire.responses⟩, answer) := by
  unfold checkConcreteEPH
  rw [readNativeInputs_exact]
  exact Iff.of_eq (@decide_eq_true_eq _ (nativeDeviceChecksDecision p256_order_annihilates messageHash pg tomGT tomHT
    ((codecAt).nativeStatement statement cfg.bx)
    (⟨(codecAt).nativeFirst statement wire.first, wire.responses⟩, answer)))

end DeviceBinding.AcceptedTranscript

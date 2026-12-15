-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CredentialDeviceWiring

/-! # The public device predicate on signed scalar values

The signature is the actual local output. This public implication
does not by itself bind a verification point. That further statement
uses the retained first message and the compatible sibling. -/

namespace DeviceBinding.CredentialDevice
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {G1 Tom Out : Type} {limbs N : ℕ} {profile : Profile} {cfg : TransferConfig}
variable (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps N)
variable (device : CanonicalDevicePort codec Out)
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Body" => codec.CompactProof (profile := profile)

variable (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar)

def predicate (s : codec.Stmt) (values : List BLSScalar)
    (sig : Signing.Signature P256Scalar) : Prop :=
  let _ := p256ScalarModule order
  IsDeviceEncoding cfg.bx (values.map ZMod.val) ∧
  ∃ Q, Q ≠ (0 : P256Point) ∧
    p256CanonicalCoordinates Q = some (keyXY cfg.bx (values.map ZMod.val)) ∧
    SignatureValid p256XModOrder p256Generator Q (messageHash s.val) sig.1 sig.2

variable [AddCommGroup Tom] [Module TomScalar Tom] (GT HT : Tom)
local notation "R" => codec.compactMeaning order messageHash GT HT

theorem implements (s : codec.Stmt) (ops : DeviceOpenings)
    (sig : Signing.Signature P256Scalar)
    (enc : (R).iss s (ops.map Prod.fst)) (rel : (R).rel s ops sig) :
    predicate codec order messageHash s (ops.map Prod.fst) sig := by
  refine ⟨enc,?_⟩
  rw [List.map_map]
  exact rel

variable {L : ℕ} (pos : Fin N → Fin L)
omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem signed {s : codec.Stmt} (m : Fin L → BLSScalar)
    (sig : Signing.Signature P256Scalar)
    (h : predicate codec order messageHash s
      (((deviceWire codec).filterMap fun j => (List.ofFn pos)[j]?).map m) sig) :
    let _ := p256ScalarModule order
    IsDeviceEncoding cfg.bx (limbsOf codec pos m) ∧
    ∃ Q, Q ≠ (0 : P256Point) ∧
      p256CanonicalCoordinates Q = some (keyXY cfg.bx (limbsOf codec pos m)) ∧
      SignatureValid p256XModOrder p256Generator Q (messageHash s.val) sig.1 sig.2 := by
  unfold predicate at h
  rw [limbs_eq] at h
  exact h

end DeviceBinding.CredentialDevice

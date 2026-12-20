-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CredentialDeviceWiring

/-! # The signature returned on the actual device pair

For the point statement one needs the original first message and the
compatible sibling, in addition to the public statement. No issuer
secret, signing history or credential algorithm is used here. -/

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
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
    (pg : PedGens G1) (GT HT : Tom)
local notation "FS" => codec.compactFS (profile := profile) order messageHash pg GT HT
local notation "Slot" => mixedDeviceSlot profile limbs cfg.reps cfg.bc
local notation "Extract" => codec.compactExt (profile := profile) order messageHash pg GT HT
local notation "MeaningOf" => codec.compactMeaning order messageHash GT HT

variable {L : ℕ} (pos : Fin N → Fin L)
  (o : Out) (a : MixedChallenge profile limbs cfg.reps cfg.bc)
  (b : codec.CompactProof (profile := profile))

def verifiesAt (s : codec.Stmt) (K : P256Point) (vs : List BLSScalar)
    (sig : Signing.Signature P256Scalar) : Prop :=
  let _ := p256ScalarModule order
  let h := messageHash s.val
  ∃ Q : P256Point, Q ≠ 0 ∧
    p256CanonicalCoordinates Q = some (keyXY cfg.bx (vs.map ZMod.val)) ∧
    SignatureValid p256XModOrder p256Generator Q h sig.1 sig.2 ∧
    Signing.verificationPoint p256Generator Q h sig = K

variable [DecidableEq G1] [DecidableEq Tom]

theorem returned (m : Fin L → BLSScalar) (ρ : Fin L → BLSScalar)
    (sig : Signing.Signature P256Scalar)
    (good : IsDeviceEncoding cfg.bx (limbsOf codec pos m))
    (h : CompatPair FS Slot (device.statement o) (body codec device o a) b)
    (exactRead : (Extract) (device.statement o) (body codec device o a) b =
      .inl ((((deviceWire codec).filterMap fun j => (List.ofFn pos)[j]?).map
        (fun i => (m i,ρ i))),sig)) :
    verifiesAt codec order messageHash (device.statement o)
      (signingTarget device o).presentedK
      (List.ofFn fun j => m (pos (codec.request.corePosition j))) sig := by
  have res := pointSound codec device order messageHash pg GT HT o a b h
  rw [exactRead] at res
  have key := res.2
  rw [projected,List.map_ofFn] at key
  have enc : IsDeviceEncoding cfg.bx
      ((List.ofFn (fun j => (m (pos (codec.request.corePosition j)),ρ (pos (codec.request.corePosition j))))).map
        (fun t => t.1.val)) := by
    rw [List.map_ofFn]
    exact good
  unfold verifiesAt
  have out := key enc
  unfold ParsedDeviceSignatureAt at out
  simp only [List.map_ofFn,Function.comp_def] at out ⊢
  exact out

end DeviceBinding.CredentialDevice

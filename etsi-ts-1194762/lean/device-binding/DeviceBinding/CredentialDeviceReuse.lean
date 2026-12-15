-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CredentialDevicePort

/-! # Reusing a parsed device port across distinct packet types

Equality of the public address fixes the original canonical statement
and first message. Responses and replies must still be compared. There
is no assumption that a changed context has the same device message. -/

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

variable {Other : Type} (other : CanonicalDevicePort codec Other)
    (o : Out) (u : Other)

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
theorem agree (hk : address codec device o = address codec other u)
    (resp : device.response o = other.response u) (a : Answer) :
    device.statement o = other.statement u ∧
    body codec device o a = body codec other u a ∧
    signingTarget device o = signingTarget other u := by
  obtain ⟨msg,first⟩ := same_key codec device other o u hk
  unfold body signingTarget
  rw [msg,first,resp]
  exact ⟨rfl,rfl,rfl⟩

theorem sameVerifier [DecidableEq (MixedChallenge profile limbs cfg.reps cfg.bc)]
    (hk : address codec device o = address codec other u)
    (resp : device.response o = other.response u) (a c : Answer) :
    (FS).accepts (device.statement o) (body codec device o a) c =
      (FS).accepts (other.statement u) (body codec other u a) c := by
  obtain ⟨msg,π,_⟩ := agree codec device other o u hk resp a
  rw [msg,π]

theorem sameExtraction (hk : address codec device o = address codec other u)
    (resp : device.response o = other.response u) (a : Answer) (b : Body) :
    (CompatPair FS Slot (device.statement o) (body codec device o a) b ↔
      CompatPair FS Slot (other.statement u) (body codec other u a) b) ∧
    (Extract) (device.statement o) (body codec device o a) b =
      (Extract) (other.statement u) (body codec other u a) b := by
  obtain ⟨msg,π,_⟩ := agree codec device other o u hk resp a
  rw [msg,π]
  exact ⟨Iff.rfl,rfl⟩

end DeviceBinding.CredentialDevice

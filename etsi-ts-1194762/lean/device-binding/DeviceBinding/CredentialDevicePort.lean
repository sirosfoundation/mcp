-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalSigningTarget

/-! # A core-independent reader for the original parsed device slot

Use the original codec, logical key, entire padded challenge, and
native verifier. Only the map from the surrounding packet into the
canonical device fields can vary with the credential core. -/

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

def body (o : Out) (a : Answer) : Body :=
  ⟨device.first o,device.response o,a⟩

def address (o : Out) : LogicalDeviceKey :=
  codec.hashIn (device.statement o) (device.first o)

theorem canonical_key (o : Out) :
    codec.mixedHashIn (device.statement o) (device.first o) =
      Sum.inr (address codec device o) := rfl

theorem same_key {Other : Type} (other : CanonicalDevicePort codec Other)
    (o : Out) (u : Other) (eq : address codec device o = address codec other u) :
    device.statement o = other.statement u ∧ device.first o = other.first u :=
  codec.hashIn_inj eq

variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
    (pg : PedGens G1) (GT HT : Tom)
local notation "FS" => codec.compactFS (profile := profile) order messageHash pg GT HT
local notation "Slot" => mixedDeviceSlot profile limbs cfg.reps cfg.bc
local notation "Extract" => codec.compactExt (profile := profile) order messageHash pg GT HT
local notation "MeaningOf" => codec.compactMeaning order messageHash GT HT

theorem native [DecidableEq (MixedChallenge profile limbs cfg.reps cfg.bc)]
    (o : Out) (a c : Answer) :
    (FS).accepts (device.statement o) (body codec device o a) c =
      (mixedDeviceFS order messageHash pg GT HT profile limbs cfg).accepts
        (codec.nativeStatement (device.statement o) cfg.bx)
        (codec.toMixed (device.statement o) (body codec device o a)) c :=
  codec.compactFS_accepts order messageHash pg GT HT _ _ c

omit [Module BLSScalar G1] in
theorem wired (o : Out) (v : List G1)
    (hv : v = List.ofFn (DeviceCanonicalCodecs.Stmt.decoded codec (device.statement o)).coreCommitments) :
    (∀ i ∈ deviceWire codec, i < v.length) ∧
    (MeaningOf).commits (device.statement o) = (deviceWire codec).map (fun i => v.getD i 0) :=
  deviceWire_spec codec (device.statement o) v cfg.bx hv

theorem pointSound [DecidableEq G1] [DecidableEq Tom] (o : Out) (a : Answer) (b : Body)
    (h : CompatPair FS Slot (device.statement o) (body codec device o a) b) :
    ParsedDeviceResultAt order messageHash pg GT HT
      (codec.nativeStatement (device.statement o) cfg.bx).val
      (signingTarget device o).presentedK
      ((Extract) (device.statement o) (body codec device o a) b) := by
  let s := device.statement o
  let π := body codec device o a
  have hn := codec.compactFS_compatPair order messageHash pg GT HT s π b h
  have hx := mixedDeviceExecutableExt_point_sound (order := order) (messageHash := messageHash)
    (pg := pg) (GT := GT) (HT := HT) (codec.nativeStatement s cfg.bx)
    (codec.toMixed s π) (codec.toMixed s b) (by simpa only [mixedDeviceExecutableFS_eq,
      mixedDeviceExecutableSlot_eq] using hn)
  rw [mixedDeviceExecutableExt_eq] at hx
  exact hx

end DeviceBinding.CredentialDevice

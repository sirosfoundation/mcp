-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedChallenge
import DeviceBinding.NativeDevice

/-! # The parsed device extractor on common challenge answers

An oracle answer decorates the parsed body. Both challenge components are
retained to match the common compact interface. The first message still
consists of the parsed announcements, which determine its verification address.
-/

namespace DeviceBinding

abbrev MixedDeviceProof (G1 Tom : Type) (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :=
  NativeDeviceProof G1 Tom profile limbs cfg × FieldWord

def mixedDeviceProof {G1 Tom : Type} {profile : Profile} {limbs : Nat} {cfg : TransferConfig}
    (body : ParsedDeviceBody G1 Tom limbs cfg.reps) (a : MixedChallenge profile limbs cfg.reps cfg.bc) :
    MixedDeviceProof G1 Tom profile limbs cfg :=
  ((body, a.2), a.1)

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]

noncomputable def mixedDeviceFS (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :
    Star.CompactFS (DeviceSlotStatement G1 limbs) (MixedDeviceProof G1 Tom profile limbs cfg)
      (DeviceAnnouncements G1 Tom limbs cfg.reps) (MixedChallenge profile limbs cfg.reps cfg.bc) :=
  compactFSWithPadding (Equiv.prodComm _ _) (nativeDeviceFS order messageHash pg GT HT profile limbs cfg)

variable {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
  {pg : Socket.PedGens G1} {GT HT : Tom} {cfg : TransferConfig} {profile : Profile} {limbs : Nat}

@[simp] theorem mixedDeviceFS_firstMsg_decorated (s : DeviceSlotStatement G1 limbs)
    (body : ParsedDeviceBody G1 Tom limbs cfg.reps) (a : MixedChallenge profile limbs cfg.reps cfg.bc) :
    (mixedDeviceFS order messageHash pg GT HT profile limbs cfg).firstMsg s
      (mixedDeviceProof body a) = body.first := rfl

@[simp] theorem mixedDeviceFS_chal_decorated (s : DeviceSlotStatement G1 limbs)
    (body : ParsedDeviceBody G1 Tom limbs cfg.reps) (a : MixedChallenge profile limbs cfg.reps cfg.bc) :
    (mixedDeviceFS order messageHash pg GT HT profile limbs cfg).chal s (mixedDeviceProof body a) = a := rfl

/-- At the decorating oracle answer, compact acceptance is the parsed non-batched verifier. -/
theorem mixedDeviceFS_accepts_decorated [DecidableEq (MixedChallenge profile limbs cfg.reps cfg.bc)]
    (s : DeviceSlotStatement G1 limbs) (body : ParsedDeviceBody G1 Tom limbs cfg.reps)
    (a : MixedChallenge profile limbs cfg.reps cfg.bc) :
    (mixedDeviceFS order messageHash pg GT HT profile limbs cfg).accepts s (mixedDeviceProof body a) a = true ↔
      nativeDeviceChecks order messageHash pg GT HT s (body, a.2) := by
  classical
  simp only [Star.CompactFS.accepts, mixedDeviceFS_chal_decorated, decide_true, Bool.and_true]
  change decide (nativeDeviceChecks order messageHash pg GT HT s (body, a.2)) = true ↔
    nativeDeviceChecks order messageHash pg GT HT s (body, a.2)
  exact decide_eq_true_iff

/-- Pull a verified compatible pair back to the exact native challenge interface. -/
theorem mixedDevice_compatPair (s : DeviceSlotStatement G1 limbs)
    (π π' : MixedDeviceProof G1 Tom profile limbs cfg)
    (h : Socket.CompatPair (mixedDeviceFS order messageHash pg GT HT profile limbs cfg)
      (mixedDeviceSlot profile limbs cfg.reps cfg.bc) s π π') :
    Socket.CompatPair (nativeDeviceFS order messageHash pg GT HT profile limbs cfg)
      (deviceDerivedSlot profile limbs cfg.reps cfg.bc).toPair s π.1 π'.1 :=
  compactFSWithPadding_compatPair (Equiv.prodComm _ _) _ _ (deviceDerivedSlot_bound _ _ _ _) s π π' h

noncomputable def mixedDeviceExt (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig)
    (s : DeviceSlotStatement G1 limbs) (π π' : MixedDeviceProof G1 Tom profile limbs cfg) :
    (nativeDeviceMeaning (G1 := G1) order messageHash GT HT limbs).Result :=
  nativeDeviceExt order messageHash pg GT HT profile limbs cfg s π.1 π'.1

theorem mixedDevice_pairSound (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :
    Socket.PairSound (mixedDeviceFS order messageHash pg GT HT profile limbs cfg)
      (mixedDeviceSlot profile limbs cfg.reps cfg.bc) (nativeDeviceMeaning order messageHash GT HT limbs) pg
      (mixedDeviceExt order messageHash pg GT HT profile limbs cfg) := by
  intro s π π' h
  exact nativeDevice_pairSound order messageHash pg GT HT profile limbs cfg s π.1 π'.1
    (mixedDevice_compatPair s π π' h)

end DeviceBinding

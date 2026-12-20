-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalDeviceKey

/-! # The mixed device verifier and extractor on canonical logical keys -/

namespace DeviceBinding

set_option exponentiation.threshold 1024

namespace DeviceCanonicalCodecs

variable {G1 Tom : Type} {limbs coreCount : Nat} {profile : Profile} {cfg : TransferConfig}
variable (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount)

/-- The responses and oracle answer do not contribute to the first message. -/
structure CompactProof where
  first : codec.First
  response : DeviceResponses limbs cfg.reps
  answer : MixedChallenge profile limbs cfg.reps cfg.bc

/-- Recover exactly the native mixed device proof from decoded first messages and the decoration. -/
noncomputable def toMixed (s : codec.Stmt) (π : codec.CompactProof (profile := profile)) :
    MixedDeviceProof G1 Tom profile limbs cfg :=
  mixedDeviceProof ⟨codec.nativeFirst s π.first, π.response⟩ π.answer

variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
variable (pg : Socket.PedGens G1) (GT HT : Tom)

/-- The existing mixed verifier, reading the non-overlapping canonical statement and first message. -/
noncomputable def compactFS : Star.CompactFS codec.Stmt (codec.CompactProof (profile := profile))
    codec.First (MixedChallenge profile limbs cfg.reps cfg.bc) where
  checks s π := (mixedDeviceFS order messageHash pg GT HT profile limbs cfg).checks
    (codec.nativeStatement s cfg.bx) (codec.toMixed s π)
  firstMsg _ π := π.first
  chal _ π := π.answer

/-- Decorating the body does not change the logical device address. -/
theorem hashOf_decorated (s : codec.Stmt) (first : codec.First)
    (response : DeviceResponses limbs cfg.reps) (a : MixedChallenge profile limbs cfg.reps cfg.bc) :
    codec.hashIn s ((codec.compactFS order messageHash pg GT HT).firstMsg s
      (⟨first, response, a⟩ : codec.CompactProof (profile := profile))) = codec.hashIn s first := rfl

/-- Canonical acceptance is exact acceptance by the existing mixed device verifier. -/
theorem compactFS_accepts [DecidableEq (MixedChallenge profile limbs cfg.reps cfg.bc)]
    (s : codec.Stmt) (π : codec.CompactProof (profile := profile))
    (a : MixedChallenge profile limbs cfg.reps cfg.bc) :
    (codec.compactFS order messageHash pg GT HT).accepts s π a =
      (mixedDeviceFS order messageHash pg GT HT profile limbs cfg).accepts
        (codec.nativeStatement s cfg.bx) (codec.toMixed s π) a := rfl

/-- The canonical statement carries exactly the selected commitments and the original message. -/
noncomputable def compactMeaning : Socket.Meaning BLSScalar G1 codec.Stmt :=
  let m := nativeDeviceMeaning (G1 := G1) order messageHash GT HT limbs
  ⟨fun s => m.commits (codec.nativeStatement s cfg.bx), fun s => m.iss (codec.nativeStatement s cfg.bx),
    m.Wit, fun s => m.rel (codec.nativeStatement s cfg.bx), m.Brk, fun s => m.breaks (codec.nativeStatement s cfg.bx)⟩

noncomputable def compactExt (s : codec.Stmt)
    (π π' : codec.CompactProof (profile := profile)) : (codec.compactMeaning order messageHash GT HT).Result :=
  mixedDeviceExt order messageHash pg GT HT profile limbs cfg
    (codec.nativeStatement s cfg.bx) (codec.toMixed s π) (codec.toMixed s π')

/-- A canonical compatible pair gives a pair on the already certified native mixed device slot.
    Equality of the raw tails supplies native first-message equality because both use the same T. -/
theorem compactFS_compatPair (s : codec.Stmt) (π π' : codec.CompactProof (profile := profile))
    (h : Socket.CompatPair (codec.compactFS order messageHash pg GT HT)
      (mixedDeviceSlot profile limbs cfg.reps cfg.bc) s π π') :
    Socket.CompatPair (mixedDeviceFS order messageHash pg GT HT profile limbs cfg)
      (mixedDeviceSlot profile limbs cfg.reps cfg.bc) (codec.nativeStatement s cfg.bx)
      (codec.toMixed s π) (codec.toMixed s π') := by
  obtain ⟨⟨hc, hc', hfirst, hne⟩, hcompat⟩ := h
  exact ⟨⟨hc, hc', congrArg (codec.nativeFirst s) hfirst, hne⟩, hcompat⟩

/-- The canonical domain preserves the actual mixed slot's extraction result. -/
theorem compactFS_pairSound :
    Socket.PairSound (codec.compactFS order messageHash pg GT HT)
      (mixedDeviceSlot profile limbs cfg.reps cfg.bc) (codec.compactMeaning order messageHash GT HT) pg
      (codec.compactExt order messageHash pg GT HT) := by
  intro s π π' h
  have holds := mixedDevice_pairSound order messageHash pg GT HT profile limbs cfg
    (codec.nativeStatement s cfg.bx) (codec.toMixed s π) (codec.toMixed s π')
    (codec.compactFS_compatPair order messageHash pg GT HT s π π' h)
  unfold compactExt
  revert holds
  cases mixedDeviceExt order messageHash pg GT HT profile limbs cfg
    (codec.nativeStatement s cfg.bx) (codec.toMixed s π) (codec.toMixed s π') <;> exact id

end DeviceCanonicalCodecs

end DeviceBinding

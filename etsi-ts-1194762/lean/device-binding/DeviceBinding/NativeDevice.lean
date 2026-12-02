-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SocketAdapter

/-! # The native compact device slot

The compact proof is the parsed body with a derived oracle-answer decoration.
Its checks are the non-batched verifier. The first message is exactly the
parsed announcements. The logical extractor is one fixed function of the
statement and both decorated proofs.

For A.7.2.7.3, the link supplies the `C[1]` opening through the folded
transfer openings. In the compatible SM round, the bit-0 opening and the
extracted `P3` opening determine `C[1]` by subtraction. These are the two
sources used by `parsedDevice_socketResult`.
-/

namespace DeviceBinding

abbrev DeviceSlotStatement (G1 : Type) (limbs : Nat) :=
  {stmt : PublicStatement G1 // stmt.commitments.length = limbs}

structure ParsedDeviceBody (G1 Tom : Type) (limbs reps : Nat) where
  first : DeviceAnnouncements G1 Tom limbs reps
  reply : DeviceResponses limbs reps

abbrev NativeDeviceProof (G1 Tom : Type) (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :=
  ParsedDeviceBody G1 Tom limbs cfg.reps × (BindingDigest × ChallengeWords profile limbs cfg.reps cfg.bc)

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]

def nativeDeviceChecks (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    {profile : Profile} {limbs : Nat} {cfg : TransferConfig}
    (s : DeviceSlotStatement G1 limbs) (π : NativeDeviceProof G1 Tom profile limbs cfg) : Prop :=
  let h := s.property.symm
  let body := cast (congrArg (fun n => ParsedDeviceBody G1 Tom n cfg.reps) h) π.1
  let words := cast (congrArg (fun n => ChallengeWords profile n cfg.reps cfg.bc) h) π.2.2
  ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg s.val body.first words body.reply

/-- Compact verification reads a derived challenge answer supplied by the oracle experiment. -/
noncomputable def nativeDeviceFS (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :
    Star.CompactFS (DeviceSlotStatement G1 limbs) (NativeDeviceProof G1 Tom profile limbs cfg)
      (DeviceAnnouncements G1 Tom limbs cfg.reps) (BindingDigest × ChallengeWords profile limbs cfg.reps cfg.bc) := by
  classical
  exact ⟨fun s π => decide (nativeDeviceChecks order messageHash pg GT HT s π),
    fun _ π => π.1.first, fun _ π => π.2⟩

noncomputable def nativeDeviceMeaning (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (GT HT : Tom) (limbs : Nat) :
    Socket.Meaning BLSScalar G1 (DeviceSlotStatement G1 limbs) :=
  let m := parsedSocketMeaning (G1 := G1) order messageHash GT HT
  ⟨fun s => m.commits s.val, fun s => m.iss s.val, m.Wit, fun s => m.rel s.val,
    m.Brk, fun s => m.breaks s.val⟩

variable {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
  {pg : Socket.PedGens G1} {GT HT : Tom} {cfg : TransferConfig} {profile : Profile} {limbs : Nat}

theorem nativeDevicePairResult (s : DeviceSlotStatement G1 limbs)
    (π π' : NativeDeviceProof G1 Tom profile limbs cfg)
    (h : Socket.CompatPair (nativeDeviceFS order messageHash pg GT HT profile limbs cfg)
      (deviceDerivedSlot profile limbs cfg.reps cfg.bc).toPair s π π') :
    ∃ r, (nativeDeviceMeaning order messageHash GT HT limbs).Holds pg s r := by
  rcases s with ⟨s, hCount⟩
  subst limbs
  obtain ⟨⟨ha, hb, hfirst, _⟩, hcompat⟩ := h
  classical
  have ha' := of_decide_eq_true ha
  have hb' := of_decide_eq_true hb
  change ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg s π.1.first π.2.2 π.1.reply at ha'
  change ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg s π'.1.first π'.2.2 π'.1.reply at hb'
  change π.1.first = π'.1.first at hfirst
  rw [← hfirst] at hb'
  obtain ⟨r, hr⟩ := parsedDevice_socketResult ha' hb' hcompat
  exact ⟨r, by cases r <;> exact hr⟩

/-- A fixed logical extractor from the verified pair result. The ordered transfer
opens come from the finite repetition search and the local witness from its
certified group equations. This choice-based adapter has no runtime claim. -/
noncomputable def nativeDeviceExt (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig)
    (s : DeviceSlotStatement G1 limbs) (π π' : NativeDeviceProof G1 Tom profile limbs cfg) :
    (nativeDeviceMeaning (G1 := G1) order messageHash GT HT limbs).Result := by
  classical
  exact if h : Socket.CompatPair (nativeDeviceFS order messageHash pg GT HT profile limbs cfg)
      (deviceDerivedSlot profile limbs cfg.reps cfg.bc).toPair s π π'
    then Classical.choose (nativeDevicePairResult s π π' h)
    else .inl ([], (0, 0))

theorem nativeDevice_pairSound (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :
    Socket.PairSound (nativeDeviceFS order messageHash pg GT HT profile limbs cfg)
      (deviceDerivedSlot profile limbs cfg.reps cfg.bc).toPair
      (nativeDeviceMeaning order messageHash GT HT limbs) pg
      (nativeDeviceExt order messageHash pg GT HT profile limbs cfg) := by
  intro s π π' h
  classical
  unfold nativeDeviceExt
  rw [dite_eq_left h]
  exact Classical.choose_spec (nativeDevicePairResult s π π' h)

end DeviceBinding

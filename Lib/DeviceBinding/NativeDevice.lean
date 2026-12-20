-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SocketAdapter

/-! # The native compact device slot

The compact proof is the parsed body with a derived oracle-answer decoration.
Its checks are the non-batched verifier. The first message is exactly the
parsed announcements. The extractor is one fixed function of the statement and both decorated proofs.

For A.7.2.7.3, the link supplies the `C[1]` opening through the folded
transfer openings. In the compatible SM round, the bit-0 opening and the
extracted `P3` opening determine `C[1]` by subtraction. These are the two
sources used by `parsedDeviceExtract`.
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

/-- The selected result is computed from the checked transcript's transfer,
curve, link and SM entries and the second transcript's responses. -/
def nativeDeviceExtract [DecidableEq Tom] (s : DeviceSlotStatement G1 limbs)
    (π π' : NativeDeviceProof G1 Tom profile limbs cfg)
    (ha : nativeDeviceChecks order messageHash pg GT HT s π)
    (compat : Compatible π.2.2 π'.2.2) :
    (nativeDeviceMeaning (G1 := G1) order messageHash GT HT limbs).Result := by
  rcases s with ⟨s, hCount⟩
  subst limbs
  change ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg s π.1.first π.2.2 π.1.reply at ha
  exact parsedDeviceExtract ha π'.1.reply compat

/-- A verified native pair preserves the original statement and exact announced point. -/
theorem nativeDeviceExtract_point_sound [DecidableEq Tom] (s : DeviceSlotStatement G1 limbs)
    (π π' : NativeDeviceProof G1 Tom profile limbs cfg)
    (ha : nativeDeviceChecks order messageHash pg GT HT s π)
    (hb : nativeDeviceChecks order messageHash pg GT HT s π')
    (hfirst : π.1.first = π'.1.first) (compat : Compatible π.2.2 π'.2.2) :
    ParsedDeviceResultAt order messageHash pg GT HT s.val π.1.first.noncePoint
      (nativeDeviceExtract s π π' ha compat) := by
  rcases s with ⟨s, hCount⟩
  subst limbs
  change ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg s π.1.first π.2.2 π.1.reply at ha
  change ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg s π'.1.first π'.2.2 π'.1.reply at hb
  rw [← hfirst] at hb
  exact parsedDevice_extract_point_sound (c := π.2) (c' := π'.2) ha hb compat

private theorem nativeDeviceExtract_sound [DecidableEq Tom] (s : DeviceSlotStatement G1 limbs)
    (π π' : NativeDeviceProof G1 Tom profile limbs cfg)
    (ha : nativeDeviceChecks order messageHash pg GT HT s π)
    (hb : nativeDeviceChecks order messageHash pg GT HT s π')
    (hfirst : π.1.first = π'.1.first) (compat : Compatible π.2.2 π'.2.2) :
    (nativeDeviceMeaning order messageHash GT HT limbs).Holds pg s (nativeDeviceExtract s π π' ha compat) := by
  have holds := (nativeDeviceExtract_point_sound s π π' ha hb hfirst compat).holds
  revert holds
  cases nativeDeviceExtract s π π' ha compat <;> exact id

/-- The fixed socket extractor uses the deterministic local selection on accepted
compatible inputs. Its wrapper uses classical decidability of compact acceptance
and Tom group equality at this algebraic interface. -/
noncomputable def nativeDeviceExt (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig)
    (s : DeviceSlotStatement G1 limbs) (π π' : NativeDeviceProof G1 Tom profile limbs cfg) :
    (nativeDeviceMeaning (G1 := G1) order messageHash GT HT limbs).Result := by
  classical
  exact if h : Socket.CompatPair (nativeDeviceFS order messageHash pg GT HT profile limbs cfg)
      (deviceDerivedSlot profile limbs cfg.reps cfg.bc).toPair s π π'
    then nativeDeviceExtract s π π' (of_decide_eq_true h.1.1) ((deviceDerivedSlot_compat_iff π.2 π'.2).mp h.2)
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
  exact nativeDeviceExtract_sound s π π' (of_decide_eq_true h.1.1) (of_decide_eq_true h.1.2.1)
    h.1.2.2.1 ((deviceDerivedSlot_compat_iff π.2 π'.2).mp h.2)

theorem nativeDevicePairResult (s : DeviceSlotStatement G1 limbs)
    (π π' : NativeDeviceProof G1 Tom profile limbs cfg)
    (h : Socket.CompatPair (nativeDeviceFS order messageHash pg GT HT profile limbs cfg)
      (deviceDerivedSlot profile limbs cfg.reps cfg.bc).toPair s π π') :
    ∃ r, (nativeDeviceMeaning order messageHash GT HT limbs).Holds pg s r :=
  ⟨_, nativeDevice_pairSound order messageHash pg GT HT profile limbs cfg s π π' h⟩

end DeviceBinding

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ExecutableVerification
import DeviceBinding.MixedDeviceExtractor

/-! # Executable compact verification and extraction for typed device proofs

The executable compact socket has the same checks, decorated challenge and
first message as the logical socket. It compares all finite first-message
fields and returns the fixed extractor's result on every input. Its inputs
are parsed protocol values, the explicit P-256 annihilation theorem, the
profile's generators and message hash, and group equality implementations.
-/

namespace DeviceBinding

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1] [DecidableEq G1]
  [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Tom]
  (order : ∀ Q : P256Point, p256Order • Q = 0)
  (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)

/-- The compact check uses the same commitment-length transport as the typed verifier. -/
def nativeDeviceChecksDecision {profile : Profile} {limbs : Nat} {cfg : TransferConfig}
    (s : DeviceSlotStatement G1 limbs) (π : NativeDeviceProof G1 Tom profile limbs cfg) :
    Decidable (nativeDeviceChecks order messageHash pg GT HT s π) :=
  let h := s.property.symm
  let body := cast (congrArg (fun n => ParsedDeviceBody G1 Tom n cfg.reps) h) π.1
  let words := cast (congrArg (fun n => ChallengeWords profile n cfg.reps cfg.bc) h) π.2.2
  parsedDeviceVerifyDecision order messageHash pg.Y0 pg.Y1 GT HT cfg s.val body.first words body.reply

/-- Compact verification with executable Boolean checks and finite answer equality. -/
def nativeDeviceExecutableFS (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :
    Star.CompactFS (DeviceSlotStatement G1 limbs) (NativeDeviceProof G1 Tom profile limbs cfg)
      (DeviceAnnouncements G1 Tom limbs cfg.reps) (DeviceAnswer profile limbs cfg.reps cfg.bc) :=
  ⟨fun s π => @decide _ (nativeDeviceChecksDecision order messageHash pg GT HT s π),
    fun _ π => π.1.first, fun _ π => π.2⟩

@[simp] theorem nativeDeviceExecutableFS_eq (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :
    nativeDeviceExecutableFS order messageHash pg GT HT profile limbs cfg =
      nativeDeviceFS order messageHash pg GT HT profile limbs cfg := by
  unfold nativeDeviceExecutableFS nativeDeviceFS
  congr 1
  funext s π
  exact congrArg (fun d => @decide (nativeDeviceChecks order messageHash pg GT HT s π) d) (Subsingleton.elim _ _)

/-- The actual compatibility test scans the derived words. The digest is retained as padding. -/
def nativeDeviceExecutableSlot (profile : Profile) (limbs reps bits : Nat) :
    Socket.PairSlot (DeviceAnswer profile limbs reps bits) where
  compat a a' := @decide _ (compatibleDecision a.2 a'.2)
  ell := 2 ^ 256 * incompatibleChallengeCount profile limbs reps bits

@[simp] theorem nativeDeviceExecutableSlot_eq (profile : Profile) (limbs reps bits : Nat) :
    nativeDeviceExecutableSlot profile limbs reps bits = (deviceDerivedSlot profile limbs reps bits).toPair := by
  classical
  unfold nativeDeviceExecutableSlot deviceDerivedSlot Socket.DerivedSlot.toPair
  rw [Socket.PairSlot.mk.injEq]
  constructor
  · funext a a'
    exact congrArg (fun d => @decide (Compatible a.2 a'.2) d) (Subsingleton.elim _ _)
  · simp only [BindingDigest, Fintype.card_fin]

variable {order messageHash pg GT HT} {profile : Profile} {limbs : Nat} {cfg : TransferConfig}

private def eligible (s : DeviceSlotStatement G1 limbs) (π π' : NativeDeviceProof G1 Tom profile limbs cfg) : Prop :=
  nativeDeviceChecks order messageHash pg GT HT s π ∧ nativeDeviceChecks order messageHash pg GT HT s π' ∧
    π.1.first = π'.1.first ∧ Compatible π.2.2 π'.2.2

private def eligibleDecision (s : DeviceSlotStatement G1 limbs) (π π' : NativeDeviceProof G1 Tom profile limbs cfg) :
    Decidable (eligible (order := order) (messageHash := messageHash) (pg := pg) (GT := GT) (HT := HT) s π π') := by
  unfold eligible
  letI := nativeDeviceChecksDecision order messageHash pg GT HT s π
  letI := nativeDeviceChecksDecision order messageHash pg GT HT s π'
  letI := compatibleDecision π.2.2 π'.2.2
  infer_instance

omit [DecidableEq G1] [DecidableEq Tom] in
private theorem eligible_iff_pair (s : DeviceSlotStatement G1 limbs) (π π' : NativeDeviceProof G1 Tom profile limbs cfg) :
    eligible (order := order) (messageHash := messageHash) (pg := pg) (GT := GT) (HT := HT) s π π' ↔
      Socket.CompatPair (nativeDeviceFS order messageHash pg GT HT profile limbs cfg)
        (deviceDerivedSlot profile limbs cfg.reps cfg.bc).toPair s π π' := by
  classical
  constructor
  · rintro ⟨ha, hb, hfirst, hcompat⟩
    refine ⟨⟨decide_eq_true ha, decide_eq_true hb, hfirst, ?_⟩,
      (deviceDerivedSlot_compat_iff π.2 π'.2).mpr hcompat⟩
    intro h
    change π.2 = π'.2 at h
    exact compatible_irrefl _ (congrArg Prod.snd h ▸ hcompat)
  · rintro ⟨⟨ha, hb, hfirst, _⟩, hcompat⟩
    exact ⟨of_decide_eq_true ha, of_decide_eq_true hb, hfirst,
      (deviceDerivedSlot_compat_iff π.2 π'.2).mp hcompat⟩

/-- Total typed wrapper for the fixed local extractor. Each gate is decidable by
finite scans, and compatible pairs use the transcript-derived selector. -/
def nativeDeviceExecutableExt (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig)
    (s : DeviceSlotStatement G1 limbs) (π π' : NativeDeviceProof G1 Tom profile limbs cfg) :
    (nativeDeviceMeaning (G1 := G1) order messageHash GT HT limbs).Result :=
  letI := eligibleDecision (order := order) (messageHash := messageHash) (pg := pg) (GT := GT) (HT := HT) s π π'
  if h : eligible (order := order) (messageHash := messageHash) (pg := pg) (GT := GT) (HT := HT) s π π' then
    nativeDeviceExtract s π π' h.1 h.2.2.2
  else .inl ([], (0, 0))

/-- Equality also covers the default result outside compatible acceptance. -/
@[simp] theorem nativeDeviceExecutableExt_eq (s : DeviceSlotStatement G1 limbs)
    (π π' : NativeDeviceProof G1 Tom profile limbs cfg) :
    nativeDeviceExecutableExt order messageHash pg GT HT profile limbs cfg s π π' =
      nativeDeviceExt order messageHash pg GT HT profile limbs cfg s π π' := by
  have hiff := eligible_iff_pair (order := order) (messageHash := messageHash) (pg := pg) (GT := GT) (HT := HT) s π π'
  classical
  unfold nativeDeviceExecutableExt nativeDeviceExt
  by_cases h : eligible (order := order) (messageHash := messageHash) (pg := pg) (GT := GT) (HT := HT) s π π'
  · rw [dite_eq_left h, dite_eq_left (hiff.mp h)]
    congr 1
    exact Subsingleton.elim _ _
  · rw [dite_eq_right h, dite_eq_right (h ∘ hiff.mpr)]

/-- A compatible native pair yields an explicit Tom collision or the point-bound
meaning of the openings and signature that the executable extractor returns. -/
theorem nativeDeviceExecutableExt_point_sound (s : DeviceSlotStatement G1 limbs)
    (π π' : NativeDeviceProof G1 Tom profile limbs cfg)
    (h : Socket.CompatPair (nativeDeviceExecutableFS order messageHash pg GT HT profile limbs cfg)
      (nativeDeviceExecutableSlot profile limbs cfg.reps cfg.bc) s π π') :
    ParsedDeviceResultAt order messageHash pg GT HT s.val π.1.first.noncePoint
      (nativeDeviceExecutableExt order messageHash pg GT HT profile limbs cfg s π π') := by
  have he := (eligible_iff_pair (order := order) (messageHash := messageHash) (pg := pg)
    (GT := GT) (HT := HT) s π π').mpr (by simpa using h)
  unfold nativeDeviceExecutableExt
  rw [dite_eq_left he]
  exact nativeDeviceExtract_point_sound s π π' he.1 he.2.1 he.2.2.1 he.2.2.2

/-- Executable native socket soundness with the same meaning and fallback as the fixed extractor. -/
theorem nativeDeviceExecutable_pairSound (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :
    Socket.PairSound (nativeDeviceExecutableFS order messageHash pg GT HT profile limbs cfg)
      (nativeDeviceExecutableSlot profile limbs cfg.reps cfg.bc) (nativeDeviceMeaning order messageHash GT HT limbs) pg
      (nativeDeviceExecutableExt order messageHash pg GT HT profile limbs cfg) := by
  intro s π π' h
  rw [nativeDeviceExecutableExt_eq]
  exact nativeDevice_pairSound order messageHash pg GT HT profile limbs cfg s π π' (by simpa using h)

/-- The executable device verifier retains both components of the common oracle answer. -/
def mixedDeviceExecutableFS (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :
    Star.CompactFS (DeviceSlotStatement G1 limbs) (MixedDeviceProof G1 Tom profile limbs cfg)
      (DeviceAnnouncements G1 Tom limbs cfg.reps) (MixedChallenge profile limbs cfg.reps cfg.bc) :=
  compactFSWithPadding (Equiv.prodComm _ _) (nativeDeviceExecutableFS order messageHash pg GT HT profile limbs cfg)

@[simp] theorem mixedDeviceExecutableFS_eq (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :
    mixedDeviceExecutableFS order messageHash pg GT HT profile limbs cfg =
      mixedDeviceFS order messageHash pg GT HT profile limbs cfg := by
  unfold mixedDeviceExecutableFS mixedDeviceFS
  rw [nativeDeviceExecutableFS_eq]

/-- Executable common-slot compatibility and its finite padding factor. -/
def mixedDeviceExecutableSlot (profile : Profile) (limbs reps bits : Nat) :
    Socket.PairSlot (MixedChallenge profile limbs reps bits) where
  compat a a' := (nativeDeviceExecutableSlot profile limbs reps bits).compat a.2 a'.2
  ell := (nativeDeviceExecutableSlot profile limbs reps bits).ell * 2 ^ 384

@[simp] theorem mixedDeviceExecutableSlot_eq (profile : Profile) (limbs reps bits : Nat) :
    mixedDeviceExecutableSlot profile limbs reps bits = mixedDeviceSlot profile limbs reps bits := by
  unfold mixedDeviceExecutableSlot mixedDeviceSlot paddedPairSlot
  rw [nativeDeviceExecutableSlot_eq]
  simp only [FieldWord, Fintype.card_fin]
  rfl

/-- Padding does not change the selected device output. -/
def mixedDeviceExecutableExt (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig)
    (s : DeviceSlotStatement G1 limbs) (π π' : MixedDeviceProof G1 Tom profile limbs cfg) :
    (nativeDeviceMeaning (G1 := G1) order messageHash GT HT limbs).Result :=
  nativeDeviceExecutableExt order messageHash pg GT HT profile limbs cfg s π.1 π'.1

@[simp] theorem mixedDeviceExecutableExt_eq (s : DeviceSlotStatement G1 limbs)
    (π π' : MixedDeviceProof G1 Tom profile limbs cfg) :
    mixedDeviceExecutableExt order messageHash pg GT HT profile limbs cfg s π π' =
      mixedDeviceExt order messageHash pg GT HT profile limbs cfg s π π' :=
  nativeDeviceExecutableExt_eq s π.1 π'.1

/-- The nonce in the original mixed presentation is the point reconstructed by a
successful issued signature. The replay only supplies the second response. -/
theorem mixedDeviceExecutableExt_point_sound (s : DeviceSlotStatement G1 limbs)
    (π π' : MixedDeviceProof G1 Tom profile limbs cfg)
    (h : Socket.CompatPair (mixedDeviceExecutableFS order messageHash pg GT HT profile limbs cfg)
      (mixedDeviceExecutableSlot profile limbs cfg.reps cfg.bc) s π π') :
    ParsedDeviceResultAt order messageHash pg GT HT s.val π.1.1.first.noncePoint
      (mixedDeviceExecutableExt order messageHash pg GT HT profile limbs cfg s π π') := by
  have hn := mixedDevice_compatPair (order := order) (messageHash := messageHash) (pg := pg)
    (GT := GT) (HT := HT) s π π' (by simpa using h)
  apply nativeDeviceExecutableExt_point_sound s π.1 π'.1
  simpa using hn

/-- Executable padded socket supplies the exact standard pair-soundness premise. -/
theorem mixedDeviceExecutable_pairSound (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (profile : Profile) (limbs : Nat) (cfg : TransferConfig) :
    Socket.PairSound (mixedDeviceExecutableFS order messageHash pg GT HT profile limbs cfg)
      (mixedDeviceExecutableSlot profile limbs cfg.reps cfg.bc) (nativeDeviceMeaning order messageHash GT HT limbs) pg
      (mixedDeviceExecutableExt order messageHash pg GT HT profile limbs cfg) := by
  intro s π π' h
  rw [mixedDeviceExecutableExt_eq]
  exact mixedDevice_pairSound order messageHash pg GT HT profile limbs cfg s π π' (by simpa using h)

end DeviceBinding

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalFourSocket
import DeviceBinding.SigningTarget
import DeviceBinding.SigningLateGame

/-! # The original signing target of the canonical mixed application -/

namespace DeviceBinding
open Star Socket

set_option exponentiation.threshold 1024

/-- The issued limbs are recorded with their canonical public point. The application must
    identify the wired core openings of the accepted credential with this record. -/
structure DeviceEnrollment (width : Nat) (Q : P256Point) where
  issuedLimbs : List Nat
  issued : IsDeviceEncoding width issuedLimbs
  publicPoint : p256CanonicalCoordinates Q = some (keyXY width issuedLimbs)

abbrev DeviceOpenings := List (BLSScalar × BLSScalar)
abbrev DeviceSignatureResult := (DeviceOpenings × Signing.Signature P256Scalar) ⊕ BindingCollision TomScalar

namespace CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable (device : CanonicalDevicePort codec Out)

/-- The original output fixes the exact message and presented point before a signature exists. -/
noncomputable def signingTarget (o : Out) : Signing.LateTarget P256Point ByteArray :=
  ⟨(device.statement o).val, (DeviceCanonicalCodecs.First.decoded codec (device.first o)).noncePoint⟩

variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (scalar : Fin 3 → ScalarVerifierPort Out)
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
variable (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) codec scalar device order messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device order messageHash pg GT HT ok core plugins

/-- The selected result is exactly the fourth slot's output in the joint extractor. -/
noncomputable def selectedDeviceResult (o : Output) (π₂ : (i : Fin 4) → Proof (profile := profile) codec scalar i) :
    DeviceSignatureResult :=
  (X).ext 2 ((S).stmt 3 o) ((S).proof 3 o) (π₂ 3)

/-- Expose the actual signature returned by the fourth slot, if its result contains one. -/
noncomputable def selectedLateOutcome (o : Output) (π₂ : (i : Fin 4) → Proof (profile := profile) codec scalar i)
    (originalLog allLog : Signing.Log P256Scalar ByteArray) : Signing.LateOutcome P256Scalar P256Point ByteArray :=
  ⟨some (signingTarget device o.1),
    (selectedDeviceResult device scalar order messageHash pg GT HT ok core plugins o π₂).getLeft?.map Prod.snd,
    originalLog, allLog⟩

variable [DecidableEq G1] [DecidableEq Tom]

/-- The point-bound verifier theorem applies to the actual selected result. Its point comes
    from the original output and its second response comes from the chosen replay proof. -/
theorem selectedDeviceResult_pointSound (o : Output)
    (π₂ : (i : Fin 4) → Proof (profile := profile) codec scalar i)
    (h : CompatPairs S (X).slot o π₂) :
    ParsedDeviceResultAt order messageHash pg GT HT
      (codec.nativeStatement (device.statement o.1) cfg.bx).val
      (signingTarget device o.1).presentedK
      (selectedDeviceResult device scalar order messageHash pg GT HT ok core plugins o π₂) := by
  let s := device.statement o.1
  let π : codec.CompactProof (profile := profile) := ⟨device.first o.1, device.response o.1, o.2 3⟩
  have hp : CompatPair (codec.compactFS order messageHash pg GT HT)
      (mixedDeviceSlot profile limbs cfg.reps cfg.bc) s π (π₂ 3) := h 3
  have hn := codec.compactFS_compatPair order messageHash pg GT HT s π (π₂ 3) hp
  have hx := mixedDeviceExecutableExt_point_sound (order := order) (messageHash := messageHash)
    (pg := pg) (GT := GT) (HT := HT) (codec.nativeStatement s cfg.bx)
    (codec.toMixed s π) (codec.toMixed s (π₂ 3)) (by simpa only [mixedDeviceExecutableFS_eq,
      mixedDeviceExecutableSlot_eq] using hn)
  rw [mixedDeviceExecutableExt_eq] at hx
  exact hx

end CanonicalFourSlot

end DeviceBinding

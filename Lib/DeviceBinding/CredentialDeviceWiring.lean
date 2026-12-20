-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CredentialDevicePort

/-! # The native device guard for any credential vector

Keep EV-3 order. A slot in the commitment array and an index in
the signed message vector inhabit different types. The composition
of the two maps specifies exactly the scalar limbs to be admitted. -/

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

variable {L : ℕ} (pos : Fin N → Fin L)

theorem separated (s : codec.Stmt) (c : codec.First) (i : Fin 3) (text : ByteArray) :
    codec.mixedHashIn s c ≠ scalarKey i text := by
  fin_cases i <;> intro h <;> cases h

theorem projected :
    ((deviceWire codec).filterMap fun j => (List.ofFn pos)[j]?) =
      List.ofFn (pos ∘ codec.request.corePosition) := by
  have E : deviceWire codec = (List.ofFn codec.request.corePosition).map Fin.val := by
    rw [List.map_ofFn]
    rfl
  rw [E,List.filterMap_map,← List.map_ofFn,← List.filterMap_eq_map]
  apply List.filterMap_congr
  intro i _
  simp

theorem wire_iff {A : Type} (f : Fin L → A) (xs : List A) :
    xs = ((deviceWire codec).filterMap fun j => (List.ofFn pos)[j]?).map f ↔
      xs = List.ofFn (fun j => f (pos (codec.request.corePosition j))) := by
  rw [projected,List.map_ofFn]
  rfl

theorem ordered_values {A : Type} (m : Fin L → A) :
    ((deviceWire codec).filterMap fun b => ((List.ofFn pos)[b]?).map m) =
      List.ofFn (fun j => m (pos (codec.request.corePosition j))) := by
  rw [← List.map_filterMap,projected,List.map_ofFn]
  rfl

def limbsOf (m : Fin L → BLSScalar) : List ℕ :=
  List.ofFn (fun j => (m (pos (codec.request.corePosition j))).val)

theorem limbs_eq (m : Fin L → BLSScalar) :
    (((deviceWire codec).filterMap fun b => (List.ofFn pos)[b]?).map m).map ZMod.val =
      limbsOf codec pos m := by
  rw [projected,List.map_ofFn,List.map_ofFn]
  rfl

variable [AddCommGroup Tom] [Module TomScalar Tom]
  (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
  (GT HT : Tom)

theorem issued (s : codec.Stmt) (m : Fin L → BLSScalar) :
    (codec.compactMeaning order messageHash GT HT).iss s
      ((deviceWire codec).filterMap fun b => ((List.ofFn pos)[b]?).map m) ↔
    IsDeviceEncoding cfg.bx (limbsOf codec pos m) := by
  rw [ordered_values]
  change IsDeviceEncoding cfg.bx ((List.ofFn _).map ZMod.val) ↔ _
  rw [List.map_ofFn]
  rfl

end DeviceBinding.CredentialDevice

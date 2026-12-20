-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmState
import DeviceBinding.PSDatePmBoundPrior

/-! # The actual scalar packet and simulator preserve prior reads and bind the digest to the returned commitments -/

namespace DeviceBinding.PSDatePm.Config

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal Session
open PSDate (Holder)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg GT : Type} (C : Config L N D k Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (w : Holder L Msg) (nonce : PluginNonce) (digest : (Fin N → BlsG1) → BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)

local notation "Addr" => Address GT L N D
local notation "Cache₃" => Table GT L N D
local notation "V" => View GT L N D k Msg
local notation "Trial" => Result GT L N D k Msg
local notation "Decor" => Family.Decorated 2 (Packet L N D k Msg)

variable [DecidableEq (Address GT L N D)] (start : Table GT L N D)

def BoundCorrect (z : Trial) : Prop :=
  ∃ d, C.Correct e nonce d start z ∧
    ∀ v, z.1 = some v → v.1.1.digest = d ∧ d = digest v.1.1.commitments

theorem bound_real_ok (ok : C.Valid e w) {z : Trial}
    (h : z ∈ support (C.boundRead e w nonce digest cyclic start)) :
    C.BoundCorrect e nonce digest start z := by
  unfold boundRead readVarying at h
  erw [mem_support_bind_iff] at h
  obtain ⟨t,ht,h⟩ := h
  refine ⟨C.onTape w digest t,C.after_ok e w nonce (C.onTape w digest t) cyclic start ok ?_,?_⟩
  · rw [threeRead,mem_support_bind_iff]
    exact ⟨t,ht,h⟩
  · intro v hv
    unfold readPacket at h
    split at h
    · simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
      obtain ⟨⟨a,_⟩,_,⟨b,_⟩,_,⟨c,_⟩,_,rfl⟩ := h
      cases hv
      exact ⟨rfl,rfl⟩
    · rw [support_pure,Set.mem_singleton_iff] at h
      subst z
      cases hv

theorem bound_sim_ok (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) {z : Trial}
    (h : z ∈ support (C.boundAfter e digest cyclic base start (C.publish w nonce))) :
    C.BoundCorrect e nonce digest start z := by
  have H := C.bound_stopped e w nonce digest cyclic base start gen ok
  have hh : Pr{let x ← C.boundAfter e digest cyclic base start (C.publish w nonce)}[
      C.BoundCorrect e nonce digest start x] = 1 := by
    rw [← H.prEvent_eq,prEvent_eq_one_iff]
    intro x hx
    rw [support_map] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    unfold Session.defaultOn Session.censor
    split
    · exact ⟨digest 0,⟨fun _ _ h => h,fun _ h => h.mono (Nat.le_add_right _ _),rfl⟩,
        fun _ h => by cases h⟩
    · exact C.bound_real_ok e w nonce digest cyclic start ok ha
  exact (prEvent_eq_one_iff _ _).mp hh z h

end DeviceBinding.PSDatePm.Config

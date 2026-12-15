-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateComparison
import Socket.Credential.OracleImage

/-! # Exact reuse of a DATE-only oracle client in the two scalar layouts

The two caches need only agree on DATE cells. The core can have written
arbitrary entries of its own. The comparison preserves prior values and
the entire final DATE table, not a purported independent new reply after
an arbitrary observation. Inputs to the DATE client must match. -/

namespace DeviceBinding.DateComparison
open AcceptedTranscript Star Socket Socket.Credential OracleImage OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {L N D : ℕ} {Msg GT : Type}

def bbs : ByteArray → BbsDate.Addresses := fun v => (1,v)
def ps : ByteArray → PSDate.Address GT L N D := Sum.inr
local notation "PS" => ps (L := L) (N := N) (D := D) (GT := GT)
local notation "PKey" => PSDate.Address GT L N D

theorem onDate [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (b : BbsDate.Config L N Msg) (p : PSDate.Config L N D Msg)
    (x : BbsDate.Packet L N Msg) (y : PSDate.Packet L N D Msg)
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (a c : Fin 2 → FieldWord) (cfg : SameConfig b p) (h : SameFields x y) :
    ∃ payload : ByteArray, (BbsDate.setting (b.ports e) b.check).hashOf 1 (x,a) = bbs payload ∧
      (p.setting e).hashOf 1 (y,c) = PS payload :=
  challenge b p x y e a c cfg h

variable [DecidableEq (PSDate.Address GT L N D)]
  (σ : Cache BbsDate.Addresses FieldWord) (τ : Cache (PSDate.Address GT L N D) FieldWord)

def Consistent := project bbs σ = project PS τ

omit [DecidableEq (PSDate.Address GT L N D)] in
theorem consistent_empty :
    Consistent (GT := GT) (L := L) (N := N) (D := D) (fun _ => none) (fun _ => none) := rfl

theorem core_update (h : Consistent σ τ)
    (a : ByteArray) (c : PSDate.Core L N D × PSDate.First GT N D) (u v : Option FieldWord) :
    Consistent (Function.update σ (0,a) u) (Function.update τ (.inl c) v) := by
  unfold Consistent
  rw [outside bbs σ (0,a) u (fun _ => by simp [bbs]),
      outside PS τ (.inl c) v (fun _ => by simp [ps])]
  exact h

theorem client (h : Consistent σ τ) {α : Type}
    (P : OracleComp (unifSpec + (ByteArray →ₒ FieldWord)) α) :
    (fun z => (z.1,project bbs z.2)) <$>
      (simulateQ roImpl (simulateQ (translate bbs) P)).run σ =
    (fun z => (z.1,project PS z.2)) <$>
      (simulateQ roImpl (simulateQ (translate PS) P)).run τ := by
  have bi : Function.Injective bbs := fun _ _ e => congrArg Prod.snd e
  have pi : Function.Injective PS := fun _ _ e => Sum.inr.inj e
  unfold Consistent at h
  rw [OracleImage.run bbs bi,OracleImage.run PS pi,h]

end DeviceBinding.DateComparison

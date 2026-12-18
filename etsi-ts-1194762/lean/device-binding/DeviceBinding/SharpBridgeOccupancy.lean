-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgePublicPrice
import DeviceBinding.SharpReplayFullJoint

/-! The auxiliary count draw needs only an ordered occupancy pattern
or the marker for a missing packet. Replacing occupied entries by zero
changes neither the count law nor any clipping of the count. Actual
packet contents and prior replies remain unchanged. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Replay.HonestRun
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type}
def flags (old : Fin 3 → Option FieldWord) : Fin 3 → Bool := fun i => (old i).isSome

def occupancy (hash : Digest) (v : Ordinary Raw) : Option (Fin 3 → Bool) :=
  (priceInputs hash v).map flags

def fixedRows (b : Fin 3 → Bool) : Fin 3 → Option FieldWord :=
  fun i => if b i then some 0 else none

noncomputable def costFromBits (clip : ℕ → ℕ) (bits : Option (Fin 3 → Bool)) : ProbComp ℕ :=
  match bits with
  | none => pure 1
  | some b => (fun extra => clip (fullCost (fixedRows b) extra)) <$> ($ᵗ Replay.Words)

private theorem test_swap (w : Option FieldWord) (a : FieldWord) :
    w.getD a = a ↔
      (if w.isSome then some (0 : FieldWord) else none).getD
        (Equiv.swap (w.getD 0) 0 a) = Equiv.swap (w.getD 0) 0 a := by
  cases w with
  | none => exact iff_of_true rfl rfl
  | some u =>
    change u = a ↔ (0 : FieldWord) = Equiv.swap u 0 a
    have e := (Equiv.swap u (0 : FieldWord)).injective.eq_iff (a := u) (b := a)
    rw [Equiv.swap_apply_left] at e
    exact e.symm

theorem fullCost_pattern (old : Fin 3 → Option FieldWord) :
    fullCost old <$> ($ᵗ Replay.Words) =ᵈ
      fullCost (fixedRows (flags old)) <$> ($ᵗ Replay.Words) := by
  let turn : Replay.Words → Replay.Words := fun a i => Equiv.swap ((old i).getD 0) 0 (a i)
  have invol : Function.Involutive turn := by
    intro a
    funext i
    exact Equiv.swap_apply_self _ _ _
  have pattern : Pad.occupied (fixedRows (flags old)) = Pad.occupied old := by
    ext i
    simp only [Pad.occupied,Finset.mem_filter,Finset.mem_univ,true_and]
    cases h : old i <;> simp [fixedRows,flags,h]
  have length : longCount (fixedRows (flags old)) = longCount old := by
    unfold longCount
    rw [pattern]
  have costs (a : Replay.Words) :
      fullCost (fixedRows (flags old)) (turn a) = fullCost old a := by
    have pass : Pad.accept old a ↔ Pad.accept (fixedRows (flags old)) (turn a) :=
      forall_congr' fun i => test_swap (old i) (a i)
    unfold Pad.accept at pass
    unfold fullCost capCost
    simp only [length,← pass]
  have eq := (SampleableType.map_uniformSample_evalDistEq_of_bijective invol.bijective).map
    (fullCost (fixedRows (flags old)))
  simpa only [Functor.map_map,costs] using eq

theorem publicCost_bits (clip : ℕ → ℕ) (hash : Digest) (v : Ordinary Raw) :
    publicCost (fun old extra => clip (fullCost old extra)) hash v =ᵈ
      costFromBits clip (occupancy hash v) := by
  unfold publicCost occupancy
  cases priceInputs hash v with
  | none => exact EvalDistEq.rfl
  | some old =>
    have eq := (fullCost_pattern old).map clip
    rw [Functor.map_map,Functor.map_map] at eq
    exact eq

theorem fullCost_bits (hash : Digest) (v : Ordinary Raw) :
    publicCost fullCost hash v =ᵈ costFromBits id (occupancy hash v) :=
  publicCost_bits id hash v

theorem cappedCost_bits (t : ℕ) (hash : Digest) (v : Ordinary Raw) :
    publicCost (fun old extra => min (fullCost old extra) (t+1)) hash v =ᵈ
      costFromBits (fun n => min n (t+1)) (occupancy hash v) :=
  publicCost_bits (fun n => min n (t+1)) hash v

end DeviceBinding.SharpDate.Bridge

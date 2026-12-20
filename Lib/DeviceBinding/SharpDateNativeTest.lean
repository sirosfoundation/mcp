-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateReader

/-! A positive test of the native DATE reader. Both proofs are produced by
the existing DATE code with the same coins and distinct scalar challenges. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.BbsDate.Profile
variable (d : DateRangePortConfig 1) (pg : PedGens BlsG1)
  (s : DateRangePortStatement) (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1))
  (z : BLSScalar × BLSScalar) (t : Tape d) (a b : FieldWord)
local notation "A" => produce d pg s cyclic z t a
local notation "B" => produce d pg s cyclic z t b
local notation "N" => d.native pg s
local notation "W" => DateRangePair.dividedDifference N A B
local notation "L" => intervalLast (dateWidth d)
theorem honest_digit (different : scalarAnswer a ≠ scalarAnswer b)
    (i : Fin (L + 1)) :
    Agm.Range.bit N W i.val = (dateWitness d z).bit i := by
  have count : Agm.Range.nK N = L + 1 := dateDigitCount d
  have hi : 3 * i.val < Agm.Range.cols N := by
    unfold Agm.Range.cols
    rw [count]
    omega
  unfold Agm.Range.bit Agm.getF
  rw [dite_eq_left hi]
  simp only [DateRangePair.dividedDifference, Agm.Range.lin, produce, dateProof,
    Nat.mul_div_cancel_left _ (by decide : 0 < 3), Nat.mul_mod_right, ite_true]
  simp only [List.getD, List.getElem?_ofFn, Fin.isLt, ↓reduceDIte, Option.getD_some]
  change (scalarAnswer a - scalarAnswer b)⁻¹ *
    (((t.2 i).1 + scalarAnswer a * (dateWitness d z).bit i) -
     ((t.2 i).1 + scalarAnswer b * (dateWitness d z).bit i)) = _
  rw [add_sub_add_left_eq_sub, ← sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr different)]

theorem honest_packing (within : z.1.val ≤ d.hi)
    (bits : ∀ i : Fin (L + 1), Agm.Range.bit N W i.val = (dateWitness d z).bit i) :
    Agm.Range.bitRel N W = none ∧ Agm.Range.vOf N W = z.1.val - d.lo := by
  have count : Agm.Range.nK N = L + 1 := dateDigitCount d
  constructor
  · unfold Agm.Range.bitRel
    rw [List.findSome?_eq_none_iff]
    intro i hi
    have lt : i < L + 1 := count ▸ List.mem_range.mp hi
    rw [bits ⟨i,lt⟩]
    simp [DateRange.Witness.bit]
  · have bases : Agm.Range.bases ((N).hi - (N).lo) =
        List.ofFn (intervalWeights (dateWidth d)) := by
      rw [intervalWeights_toList]
      rfl
    unfold Agm.Range.vOf
    rw [count, bases, ← intervalDigits_weighted (dateWidth d) (z.1.val - d.lo)
      (dateWidth_pos d) (Nat.sub_le_sub_right within _), ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    have lt : i < L + 1 := by simpa using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [bits ⟨i,lt⟩]
    change _ = intervalWeights (dateWidth d) ⟨i,lt⟩ *
      (if (dateWitness d z).bits ⟨i,lt⟩ then 1 else 0)
    have get : (List.ofFn (intervalWeights (dateWidth d))).getD i 0 =
        intervalWeights (dateWidth d) ⟨i,lt⟩ := by
      simp only [List.getD, List.getElem?_ofFn, lt, ↓reduceDIte, Option.getD_some]
    rw [get]
    by_cases h : (dateWitness d z).bits ⟨i,lt⟩ = true <;>
      simp [DateRange.Witness.bit,h]

theorem honest_reader (different : scalarAnswer a ≠ scalarAnswer b)
    (link : Opens pg s.commitment z) (lo : d.lo ≤ z.1.val) (hi : z.1.val ≤ d.hi) :
    (d.fs pg).TranscriptPair s A B ∧
    d.extract pg s A B = .inl ([z],(z.1.val,z.2)) := by
  have related := dateWitness_related d pg s cyclic z link lo hi
  have ha := dateProof_accepts d pg s cyclic z t related a
  have hb := dateProof_accepts d pg s cyclic z t related b
  simp only [CompactFS.accepts,Bool.and_eq_true] at ha hb
  have pair : (d.fs pg).TranscriptPair s A B := by
    refine ⟨ha.1,hb.1,?_,?_⟩
    · exact (dateProof_first d pg s cyclic z t (scalarAnswer a)).trans
        (dateProof_first d pg s cyclic z t (scalarAnswer b)).symm
    · exact fun h => different (ZMod.val_injective _ h)
  refine ⟨pair,?_⟩
  obtain ⟨good,value⟩ := honest_packing d pg s cyclic z t a b hi
    (honest_digit d pg s cyclic z t a b different)
  have readEq : d.extract pg s A B =
      .inl ([(z.1,Agm.Range.svOf N W)],(z.1.val,Agm.Range.svOf N W)) := by
    unfold DateRangePortConfig.extract DateRangePair.extract
    dsimp only
    rw [good]
    dsimp only
    change (Sum.inl ([(((d.lo + Agm.Range.vOf N W : Nat) : BLSScalar), Agm.Range.svOf N W)],
      (d.lo + Agm.Range.vOf N W,Agm.Range.svOf N W))) = _
    rw [value,Nat.add_sub_cancel' lo,ZMod.natCast_zmod_val]
    rfl
  have forced := d.sound pg pair
  rw [readEq] at forced
  have opened : Opens pg s.commitment (z.1,Agm.Range.svOf N W) := by
    cases forced.1 with | cons hd _ => exact hd
  have unique : Agm.Range.svOf N W = z.2 :=
    cyclic.injective (add_left_cancel (opened.symm.trans link))
  rw [readEq,unique]

end DeviceBinding.SharpDate

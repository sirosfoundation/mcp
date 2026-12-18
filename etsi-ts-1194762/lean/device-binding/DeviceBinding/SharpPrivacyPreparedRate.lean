-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyPreparedCover
import DeviceBinding.SharpPrivacyPoints

/-! The chance that the post-preparation book is nonempty, measured
before any test or retry. This is a match of public commitment metadata,
not necessarily an actual hit on a complete oracle address. -/

namespace DeviceBinding.SharpDate.Privacy.Cover.Prepared
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (index : Metadata) (d : Request) (n : PluginNonce)
    (start : Honest.Table) (keys : List Address)

def active : List Address :=
  (relevant index d n keys).filter (fun j => (start j).isSome)

def points : Finset BlsG1 :=
  ((active index d n start keys).filterMap (point index)).toFinset

def Known : Prop :=
  ∀ j ∈ active index d n start keys, (point index j).isSome

local notation "cells" => active index d n start keys
local notation "prior" => points index d n start keys
local notation "B" => book index d n start keys

theorem points_le : (prior).card ≤ (cells).length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

theorem active_le : (cells).length ≤ keys.length :=
  (List.length_filter_le _ _).trans (List.length_filter_le _ _)

/-- An unclassified occupied cell is never thrown away. Otherwise
the book is nonempty exactly at a listed prior commitment. -/
theorem match_iff (C : BlsG1) :
    (B C).Nonempty ↔ (∃ j ∈ cells, point index j = none) ∨ C ∈ prior := by
  have main : (B C).Nonempty ↔ ∃ j ∈ cells, possible index C j = true := by
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨j,hj,h⟩ := (Cover.mem_iff _ _ _).mp hv
      obtain ⟨scope,yes⟩ := List.mem_filter.mp hj
      exact ⟨j,List.mem_filter.mpr ⟨scope,by rw [h]; rfl⟩,yes⟩
    · rintro ⟨j,hj,yes⟩
      obtain ⟨scope,seen⟩ := List.mem_filter.mp hj
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp seen
      exact ⟨v,(Cover.mem_iff _ _ _).mpr ⟨j,List.mem_filter.mpr ⟨scope,yes⟩,hv⟩⟩
  rw [main,points,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨j,hj,yes⟩
    cases h : point index j with
    | none => exact Or.inl ⟨j,hj,h⟩
    | some a =>
      have eq : a = C := by simpa only [possible,h,decide_eq_true_eq] using yes
      exact Or.inr ⟨j,hj,eq ▸ h⟩
  · rintro (⟨j,hj,h⟩ | ⟨j,hj,h⟩)
    · exact ⟨j,hj,by simp [possible,h]⟩
    · exact ⟨j,hj,by simp [possible,h]⟩

theorem known_iff (known : Known index d n start keys) (C : BlsG1) :
    (B C).Nonempty ↔ C ∈ prior := by
  rw [match_iff]
  refine or_iff_right ?_
  rintro ⟨j,hj,h⟩
  exact Option.isSome_iff_ne_none.mp (known j hj) h

variable (p : Parameters) (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))

theorem sample_commitment :
    Points.commitment <$> samplePoints p =ᵈ
      (fun z : BLSScalar => z • p.pg.Y1) <$> ($ᵗ BLSScalar) := by
  simp only [samplePoints,map_bind,map_pure,publicPoints]
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun rho => ?_
  iterate 2 refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
  exact EvalDistEq.bind_const _ _

include cyclic in
theorem sample_mem (s : Finset BlsG1) :
    Pr{let v ← samplePoints p}[v.commitment ∈ s] = (s.card : ℝ≥0∞) / blsOrder := by
  classical
  have E := (sample_commitment p).prEvent_eq (fun c => c ∈ s)
  rw [prEvent_map,prEvent_map] at E
  rw [E, SampleableType.prEvent_uniformSample, ZMod.card]
  have N : (Finset.univ.filter (fun z : BLSScalar => z • p.pg.Y1 ∈ s)).card = s.card := by
    refine Finset.card_bij (fun z _ => z • p.pg.Y1) ?_ ?_ ?_
    · exact fun _ hz => (Finset.mem_filter.mp hz).2
    · exact fun _ _ _ _ e => cyclic.injective e
    · intro c hc
      obtain ⟨z,hz⟩ := cyclic.surjective c
      change z • p.pg.Y1 = c at hz
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.symm ▸ hc⟩,hz⟩
  rw [N]

include cyclic in
theorem match_rate (known : Known index d n start keys) :
    Pr{let v ← samplePoints p}[(B v.commitment).Nonempty] =
      ((prior).card : ℝ≥0∞) / blsOrder := by
  simp only [known_iff index d n start keys known]
  exact sample_mem p cyclic prior

include cyclic in
theorem match_le (known : Known index d n start keys) {m : ℕ} (size : keys.length ≤ m) :
    Pr{let v ← samplePoints p}[(B v.commitment).Nonempty] ≤ (m : ℝ≥0∞) / blsOrder := by
  rw [match_rate index d n start keys p cyclic known]
  apply ENNReal.div_le_div_right
  exact Nat.cast_le.mpr (((points_le index d n start keys).trans
    (active_le index d n start keys)).trans size)

end DeviceBinding.SharpDate.Privacy.Cover.Prepared

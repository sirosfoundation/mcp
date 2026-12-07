-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2ScalarSlots
import Socket.Proofs.Priv.ScalarSampling

/-! # Independent 48-octet draws at finite coordinate sets -/

namespace DeviceBinding.AcceptedTranscript.G2

open Socket OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

private def vectorFnEquiv (A : Type) (n : Nat) : List.Vector A n ≃ (Fin n → A) where
  toFun := List.Vector.get
  invFun := List.Vector.ofFn
  left_inv := List.Vector.ofFn_get
  right_inv := fun f => funext (List.Vector.get_ofFn f)

private theorem uniformVector_toList {A : Type} [SampleableType A] (n : Nat) :
    (List.Vector.toList <$> ($ᵗ List.Vector A n)) =ᵈ OracleComp.replicate n ($ᵗ A) := by
  induction n with
  | zero =>
    simp only [OracleComp.replicate_zero]
    have h : (fun _ : List.Vector A 0 => ([] : List A)) = List.Vector.toList := by
      funext v
      exact (List.eq_nil_of_length_eq_zero (List.Vector.toList_length v)).symm
    rw [← h, map_eq_bind_pure_comp]
    exact EvalDistEq.bind_const _ _
  | succ n ih =>
    refine (EvalDistEq.map (SampleableType.evalDistEq_uniformSample_vector_succ (α := A) n)
      List.Vector.toList).trans ?_
    rw [OracleComp.replicate_succ_bind]
    simp only [map_bind, map_pure, List.Vector.toList_cons]
    refine EvalDistEq.bind_right ($ᵗ A : ProbComp A) fun a => ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      using EvalDistEq.map ih (List.cons a)

private theorem replicate_map {A B : Type} (draw : ProbComp A) (f : A → B) (n : Nat) :
    OracleComp.replicate n (f <$> draw) = List.map f <$> OracleComp.replicate n draw := by
  induction n with
  | zero => simp [OracleComp.replicate_zero]
  | succ n ih =>
    simp only [OracleComp.replicate_succ_bind, bind_map_left, map_bind, ih, bind_pure_comp,
      Functor.map_map, List.map_cons]

private noncomputable def decodeCoordinates {I A : Type} [Fintype I] (default : A) (xs : List A) : I → A :=
  fun i => xs.getD (Fintype.equivFin I i).val default

private theorem uniformCoordinates {I A : Type} [Fintype I] [SampleableType A]
    [SampleableType (I → A)] (default : A) :
    (decodeCoordinates (I := I) default <$> OracleComp.replicate (Fintype.card I) ($ᵗ A)) =ᵈ
      ($ᵗ (I → A)) := by
  let coord := Fintype.equivFin I
  let packed := (vectorFnEquiv A (Fintype.card I)).trans (Equiv.piCongrLeft (fun _ => A) coord).symm
  refine (EvalDistEq.map (uniformVector_toList (A := A) (Fintype.card I)).symm _).trans ?_
  rw [← comp_map]
  have he : decodeCoordinates (I := I) default ∘ List.Vector.toList = packed := by
    funext v i
    change v.toList.getD (coord i).val default = v.get (coord i)
    have hi : (coord i).val < v.toList.length := by simp
    rw [List.Vector.get_eq_get_toList, ← List.getElem_eq_getD (h := hi) default]
    rfl
  rw [he]
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective packed.bijective

private theorem decode_map {I A B : Type} [Fintype I] (a : A) (f : A → B) (xs : List A) :
    decodeCoordinates (I := I) (f a) (xs.map f) = f ∘ decodeCoordinates a xs := by
  funext i
  simp [decodeCoordinates, List.getD_eq_getElem?_getD]

private theorem scalarAnswer_residue (w : FieldWord) :
    scalarAnswer w = ((ZMod.finEquiv blsOrder).toEquiv (wordResidue w)) := by
  apply ZMod.val_injective blsOrder
  rw [scalarAnswer_val]
  rfl

/-- The profile uses one independent 48-octet word per finite coordinate. -/
noncomputable def wideScalarCoordinates (I : Type) [SampleableType (I → FieldWord)] : ProbComp (I → BLSScalar) :=
  (fun words : I → FieldWord => scalarAnswer ∘ words) <$> ($ᵗ (I → FieldWord))

/-- The 48-octet reduction cost applies at the original continuation and preserves
    its full output. The uniform hybrid has independent coordinates. -/
theorem wideScalarCoordinates_tv {I Out : Type} [Fintype I]
    [SampleableType (I → FieldWord)] [SampleableType (I → BLSScalar)]
    (run : (I → BLSScalar) → ProbComp Out) :
    letI : MeasurableSpace Out := ⊤
    measureETVDist (wideScalarCoordinates I >>= run) (($ᵗ (I → BLSScalar)) >>= run) ≤
      (Fintype.card I : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace Out := ⊤
  let codec := (ZMod.finEquiv blsOrder).toEquiv
  let finish (xs : List (Fin blsOrder)) := run (codec ∘ decodeCoordinates (I := I) 0 xs)
  have uniform : OracleComp.replicate (Fintype.card I) ($ᵗ Fin blsOrder) >>= finish =ᵈ
      ($ᵗ (I → BLSScalar)) >>= run := by
    have coords := (uniformCoordinates (I := I) (0 : Fin blsOrder)).map (fun v => codec ∘ v)
    rw [← comp_map] at coords
    have mapped : ((fun v : I → Fin blsOrder => codec ∘ v) <$> ($ᵗ (I → Fin blsOrder))) =ᵈ
        ($ᵗ (I → BLSScalar)) :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective (Equiv.piCongrRight (fun _ : I => codec)).bijective
    have h := (coords.trans mapped).bind_left run
    rw [bind_map_left] at h
    exact h
  have wide : OracleComp.replicate (Fintype.card I)
      (wordResidue (r := blsOrder) <$> ($ᵗ FieldWord)) >>= finish =ᵈ wideScalarCoordinates I >>= run := by
    have words := (uniformCoordinates (I := I) (0 : FieldWord)).map
      (fun v => scalarAnswer ∘ v)
    rw [← comp_map] at words
    have h := words.bind_left run
    rw [bind_map_left] at h
    rw [replicate_map, bind_map_left]
    refine (EvalDistEq.bind_right _ (fun xs => ?_)).trans h
    change run (codec ∘ decodeCoordinates (I := I) 0 (xs.map wordResidue)) =ᵈ
      run (scalarAnswer ∘ decodeCoordinates (I := I) 0 xs)
    have zero : wordResidue (r := blsOrder) (0 : FieldWord) = 0 := rfl
    rw [← zero, decode_map]
    have pointwise : (codec ∘ wordResidue ∘ decodeCoordinates (I := I) 0 xs) =
        scalarAnswer ∘ decodeCoordinates (I := I) 0 xs :=
      funext fun _ => (scalarAnswer_residue _).symm
    rw [pointwise]
  rw [← Socket.measureETVDist_congr wide uniform]
  exact Socket.wordResidue_48octetTape_tv blsOrder (by decide) (Fintype.card I) finish

end DeviceBinding.AcceptedTranscript.G2

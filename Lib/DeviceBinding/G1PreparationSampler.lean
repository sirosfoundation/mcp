-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1PublicView
import DeviceBinding.G1FourHybrid
import Socket.Proofs.Priv.BbsDateOctetSampler

/-! # The registered wallet's shared 48-octet blinding sampler -/

namespace DeviceBinding.AcceptedTranscript.G1

open OracleComp OracleSpec ENNReal MeasureTheory Socket

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

private theorem uniformVector_toList {A : Type} [SampleableType A] (n : Nat) :
    (List.Vector.toList <$> ($ᵗ List.Vector A n)) =ᵈ OracleComp.replicate n ($ᵗ A) := by
  induction n with
  | zero =>
    simp only [OracleComp.replicate_zero]
    have he : (fun _ : List.Vector A 0 => ([] : List A)) = List.Vector.toList := by
      funext v
      exact (List.eq_nil_of_length_eq_zero (List.Vector.toList_length v)).symm
    rw [← he, map_eq_bind_pure_comp]
    exact EvalDistEq.bind_const _ _
  | succ n ih =>
    refine (EvalDistEq.map (SampleableType.evalDistEq_uniformSample_vector_succ (α := A) n)
      List.Vector.toList).trans ?_
    rw [OracleComp.replicate_succ_bind]
    simp only [map_bind, map_pure, List.Vector.toList_cons]
    refine EvalDistEq.bind_right ($ᵗ A : ProbComp A) fun a => ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      using EvalDistEq.map ih (List.cons a)

private theorem replicate_evalDistEq {A : Type} {p q : ProbComp A} (h : p =ᵈ q) (n : Nat) :
    OracleComp.replicate n p =ᵈ OracleComp.replicate n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [OracleComp.replicate_succ_bind]
    exact h.bind (fun x => ih.bind_left (fun xs => pure (x :: xs)))

private def decodeBlindings (N : Nat) (xs : List (Fin blsOrder)) : Fin N → BLSScalar :=
  fun j => ZMod.finEquiv blsOrder (xs.getD j.val 0)

private theorem decodeBlindings_uniform (N : Nat) :
    (decodeBlindings N <$> OracleComp.replicate N ($ᵗ Fin blsOrder)) =ᵈ ($ᵗ (Fin N → BLSScalar)) := by
  let byIndex : List.Vector (Fin blsOrder) N ≃ (Fin N → Fin blsOrder) :=
    ⟨List.Vector.get, List.Vector.ofFn, List.Vector.ofFn_get, fun f => funext (List.Vector.get_ofFn f)⟩
  let byResidue : (Fin N → Fin blsOrder) ≃ (Fin N → BLSScalar) :=
    Equiv.piCongrRight fun _ => (ZMod.finEquiv blsOrder).toEquiv
  let codec := byIndex.trans byResidue
  refine ((uniformVector_toList (A := Fin blsOrder) N).symm.map (decodeBlindings N)).trans ?_
  rw [← comp_map]
  have decoded : decodeBlindings N ∘ List.Vector.toList = codec := by
    funext tape j
    have hj : j.val < tape.toList.length := by simp
    change ZMod.finEquiv blsOrder (tape.toList.getD j.val 0) = ZMod.finEquiv blsOrder (tape.get j)
    rw [List.Vector.get_eq_get_toList, ← List.getElem_eq_getD (h := hj) 0]
    rfl
  rw [decoded]
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective codec.bijective

/-- Sample one independent 48-octet string for each commitment opening.
OS2IP and reduction modulo the BLS12-381 scalar order are those of the wallet sampler. -/
noncomputable def wideBlindings (N : Nat) : ProbComp (Fin N → BLSScalar) :=
  decodeBlindings N <$> OracleComp.replicate N (Socket.BbsDate.Profile.octetResidue blsOrder)

/-- The distance allowance for all separately sampled blindings. -/
noncomputable def preparationSamplerLoss (N : Nat) : ℝ≥0∞ := (N : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹

/-- Replacing all shared blindings by exact uniform field draws costs at most
one 48-octet reduction term per commitment. -/
theorem wideBlindings_tv (N : Nat) :
    viewDistance (wideBlindings N) ($ᵗ (Fin N → BLSScalar)) ≤ preparationSamplerLoss N := by
  let : MeasurableSpace (Fin N → BLSScalar) := ⊤
  change measureETVDist (wideBlindings N) ($ᵗ (Fin N → BLSScalar)) ≤ preparationSamplerLoss N
  unfold wideBlindings
  rw [Socket.measureETVDist_congr
    ((replicate_evalDistEq (Socket.BbsDate.Profile.octetResidue_law blsOrder) N).map (decodeBlindings N))
    (decodeBlindings_uniform N).symm]
  simpa only [← map_eq_bind_pure_comp, preparationSamplerLoss] using Socket.wordResidue_48octetTape_tv blsOrder (by decide) N
    (pure ∘ decodeBlindings N)

variable {N L : Nat} {Out : Type}

/-- Prepare one shared commitment vector using the actual wide wallet blindings
and the same identity check as the uniform holder. -/
noncomputable def holderPreparationWide (pg : PedGens BlsG1) (messages : Fin L → BLSScalar)
    (position : Fin N → Fin L)
    (next : Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp Out) : ProbComp Out :=
  holderPreparationWithBlindings pg messages position (wideBlindings N) next

/-- The wide-to-uniform replacement preserves the distance bound after any
randomized continuation on the prepared state, including identity rejection. -/
theorem holderPreparationWide_tv (pg : PedGens BlsG1) (messages : Fin L → BLSScalar)
    (position : Fin N → Fin L)
    (next : Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp Out) :
    viewDistance (holderPreparationWide pg messages position next)
      (holderPreparation pg messages position next) ≤ preparationSamplerLoss N := by
  let : MeasurableSpace (Fin N → BLSScalar) := ⊤
  let : MeasurableSpace Out := ⊤
  unfold viewDistance holderPreparationWide holderPreparation holderPreparationWithBlindings
  exact (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans (wideBlindings_tv N)

/-- Lift the continuation's bound to the complete experiment, retaining the
common public commitment vector, abort handling, and any final wire or cache
output chosen by the two continuations. -/
theorem holderPreparationWide_public_tv (pg : PedGens BlsG1)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • pg.Y1))
    (messages : Fin L → BLSScalar) (position : Fin N → Fin L)
    (realNext : Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp Out)
    (simNext : Option (Fin N → BlsG1) → ProbComp Out) (ε : ℝ≥0∞)
    (hAbort : viewDistance (realNext none) (simNext none) ≤ ε)
    (hNext : ∀ D, (∀ j, D j ≠ 0) → viewDistance
      (realNext (some (D, recoverBlindings pg cyclic messages position D))) (simNext (some D)) ≤ ε) :
    viewDistance (holderPreparationWide pg messages position realNext) (publicPreparation pg simNext) ≤
      preparationSamplerLoss N + ε := by
  classical
  let : MeasurableSpace Out := ⊤
  unfold viewDistance
  refine (measureETVDist_triangle _ (holderPreparation pg messages position realNext) _).trans
    (add_le_add (holderPreparationWide_tv pg messages position realNext) ?_)
  rw [Socket.measureETVDist_congr (holderPreparation_public pg cyclic messages position realNext) EvalDistEq.rfl]
  unfold publicPreparation
  refine Socket.tv_bind_discrete_le _ _ _ _ fun u => ?_
  simp only [prepareCommitments]
  split
  · rename_i hD
    exact hNext _ hD
  · exact hAbort

end DeviceBinding.AcceptedTranscript.G1

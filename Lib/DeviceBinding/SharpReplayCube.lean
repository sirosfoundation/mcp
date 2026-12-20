-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayExact

/-! Factor the unconditional law over the first three positional
words. This uses the uniform centre before any observation, and makes
no independence claim about conditioned transcripts or concrete hashes. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

namespace HonestRun
open Rewinding

private theorem first_three {C : Type} [Fintype C] [Nonempty C] (g : C → ℝ≥0∞) :
    (∑ c : Fin 9 → C, (Fintype.card (Fin 9 → C) : ℝ≥0∞)⁻¹ *
        ∏ i : Fin 3, g (c (atSlot i))) =
      (∑ a : C, (Fintype.card C : ℝ≥0∞)⁻¹ * g a)^3 := by
  let v : Fin 9 → C → ℝ≥0∞ :=
    Fin.cons g (Fin.cons g (Fin.cons g (fun _ _ => 1)))
  let d := (Fintype.card C : ℝ≥0∞)⁻¹
  have product_eq (c : Fin 9 → C) :
      ∏ i, v i (c i) = ∏ i : Fin 3, g (c (atSlot i)) := by
    simp only [v,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.prod_const_one]
    rfl
  have one : (∑ _a : C, d) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (ENNReal.natCast_ne_top _)
  calc
    _ = ∑ c : Fin 9 → C, ∏ i, d * v i (c i) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.prod_mul_distrib,product_eq,Finset.prod_const,Finset.card_univ,
        Fintype.card_fun,Nat.cast_pow,ENNReal.inv_pow]
    _ = ∏ i, ∑ a, d * v i a := (Fintype.prod_sum
      (κ := fun _ : Fin 9 => C) (fun i a => d * v i a)).symm
    _ = _ := by
      simp only [v,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_one,
        one,Finset.prod_const_one]
      rw [pow_succ,pow_two,mul_assoc]

noncomputable def onePass : ℝ≥0∞ :=
  ∑ a : FieldWord, (Fintype.card FieldWord : ℝ≥0∞)⁻¹ * (1 - fee scalarAnswer a)

theorem cube : hitRate = onePass^3 :=
  first_three (fun a : FieldWord => 1 - fee scalarAnswer a)

end HonestRun
end DeviceBinding.SharpDate.Replay

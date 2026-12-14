-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9OccupancyUnions

open OracleComp OracleSpec ENNReal
open scoped Classical
namespace DeviceBinding.Occupancy

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section

/-- Convert the integer table count to a probability in the original experiment. -/
theorem small_pr_iff {D : Type} [Fintype D] [SampleableType D] {k r : ℕ} (p : D → Prop) :
    Small k r p ↔ Pr{let x ← $ᵗ D}[p x] ≤ (r : ℝ≥0∞) / 2^k := by
  have := SampleableType.nonempty D
  have hD : (Fintype.card D : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have nz : (2 : ℝ≥0∞)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  have nt : (2 : ℝ≥0∞)^k ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  rw [small_iff p, SampleableType.prEvent_uniformSample, ENNReal.div_le_iff hD (ENNReal.natCast_ne_top _),
    div_eq_mul_inv, mul_right_comm (r : ℝ≥0∞), ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl nz) (.inl nt), mul_comm (2^k : ℕ)]
  norm_cast

end
end DeviceBinding.Occupancy

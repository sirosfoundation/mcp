-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDrawSigner

/-! # Exact refusal probability of the fresh-exponent signer

For a nonzero secret and a nonidentity message base, exactly the zero
and negative-key exponents cause refusal. This uses the actual finite
draw of BbsDraw.signer and includes both possibilities. -/

namespace DeviceBinding.BbsDraw
open MeasureTheory Star Socket Socket.Credential AnonymousEnrollment OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

theorem point (x : BLSScalar) :
    Pr{let e ← exponents}[e = x] = (blsOrder : ℝ≥0∞)⁻¹ := by
  let i : Fin blsOrder := ⟨x.val,ZMod.val_lt x⟩
  have eq : (fun a : Fin blsOrder => (a.val : BLSScalar) = x) = (fun a => a = i) := by
    funext a
    apply propext
    constructor
    · intro h
      apply Fin.ext
      exact (ZMod.val_natCast_of_lt a.isLt).symm.trans (congrArg ZMod.val h)
    · rintro rfl
      exact ZMod.natCast_zmod_val x
  rw [exponents,prEvent_map,eq,SampleableType.prEvent_uniformSample_eq_singleton,
    Fintype.card_fin]

theorem excluded (x : BLSScalar) (key : x ≠ 0) :
    Pr{let e ← exponents}[e = 0 ∨ x + e = 0] = 2 / (blsOrder : ℝ≥0∞) := by
  have eq : (fun e => x + e = 0) = (fun e => e = -x) := by
    funext e
    simp [add_comm x,eq_neg_iff_add_eq_zero]
  have sep : ∀ a : BLSScalar, a = 0 → ¬ x + a = 0 := by
    rintro a rfl
    simpa
  have split : Pr{let e ← exponents}[e = 0 ∨ x + e = 0] =
      Pr{let e ← exponents}[e = 0] + Pr{let e ← exponents}[x + e = 0] := by
    let : MeasurableSpace BLSScalar := ⊤
    simp only [prEvent_eq_evalDist_of_discrete]
    have dis : Disjoint {a : BLSScalar | a = 0} {a | x + a = 0} :=
      Set.disjoint_left.mpr (fun {a} => sep a)
    exact measure_union dis (by trivial)
  rw [split,eq,point,point,div_eq_mul_inv,two_mul]

variable {L : ℕ} {G : Type} [AddCommGroup G] [Module BLSScalar G] (g : SigGens G L) (dom x : BLSScalar) (M : Fin L → BLSScalar)

theorem refused (key : x ≠ 0) (nz : Bm g dom M ≠ 0) :
    Pr{let e ← exponents}[checkedBbsSign g dom x e M = none] =
      2 / (blsOrder : ℝ≥0∞) := by
  classical
  have ev : (fun e => checkedBbsSign g dom x e M = none) =
      (fun e => e = 0 ∨ x + e = 0) := by
    funext e
    by_cases zero : e = 0 <;> simp [checkedBbsSign,key,nz,zero]
  rw [ev,excluded x key]

end DeviceBinding.BbsDraw

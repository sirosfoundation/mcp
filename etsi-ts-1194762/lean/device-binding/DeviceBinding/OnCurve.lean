-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # Extraction for OnCurveVerify, A.7.2.7.5

The six checks below are in exactly the order used by the verifier. Their
differences extract openings of x, y, x², x³ and y². A nonzero curve
residual supplies two explicitly computed, distinct openings of L_oc.
-/

@[expose] public section

namespace DeviceBinding.OnCurve

variable {F T : Type*} [Field F] [AddCommGroup T] [Module F T]

def commit (G H : T) (x r : F) : T := x • G + r • H

structure First (T : Type*) where
  xSq : T
  xCube : T
  ySq : T
  ann : Fin 6 → T

def residual (G Cx : T) (f : First T) (b : F) : T :=
  f.ySq - f.xCube + (3 : F) • Cx - b • G

structure Verify (G H Cx Cy : T) (b : F) (f : First T) (e : F) (z : Fin 8 → F) : Prop where
  xCheck : commit G H (z 0) (z 1) = f.ann 0 + e • Cx
  yCheck : commit G H (z 2) (z 3) = f.ann 1 + e • Cy
  xSqCheck : commit Cx H (z 0) (z 4) = f.ann 2 + e • f.xSq
  xCubeCheck : commit f.xSq H (z 0) (z 5) = f.ann 3 + e • f.xCube
  ySqCheck : commit Cy H (z 2) (z 6) = f.ann 4 + e • f.ySq
  zeroCheck : z 7 • H = f.ann 5 + e • residual G Cx f b

def quotient (e e' u u' : F) : F := (e - e')⁻¹ * (u - u')

private theorem recover {G H A D : T} {e e' u u' v v' : F} (ne : e ≠ e')
    (h : commit G H u v = A + e • D) (h' : commit G H u' v' = A + e' • D) :
    commit G H (quotient e e' u u') (quotient e e' v v') = D := by
  have hd : (u - u') • G + (v - v') • H = (e - e') • D := by
    have hh := congrArg₂ (· - ·) h h'
    simp only [commit, sub_smul] at *
    calc u • G - u' • G + (v • H - v' • H) = (u • G + v • H) - (u' • G + v' • H) := by abel
      _ = _ := hh.trans (by abel)
  unfold commit quotient
  rw [mul_smul, mul_smul, ← smul_add, hd, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ne),
    one_smul]

private theorem commit_nested (G H : T) (x rx a t : F) :
    commit (commit G H x rx) H a t = commit G H (a * x) (a * rx + t) := by
  simp only [commit, smul_add, mul_smul, add_smul]
  abel

structure Extraction (F : Type*) where
  x : F
  rx : F
  y : F
  ry : F
  residualOpening : F × F
  zeroOpening : F × F

def extract (b e e' : F) (z z' : Fin 8 → F) : Extraction F :=
  let v := fun i => quotient e e' (z i) (z' i)
  let x := v 0
  let y := v 2
  let rx2 := x * v 1 + v 4
  let rx3 := x * rx2 + v 5
  let ry2 := y * v 3 + v 6
  ⟨x, v 1, y, v 3, (y^2 - x^3 + 3*x - b, ry2 - rx3 + 3*v 1), (0, v 7)⟩

theorem extract_openings {G H Cx Cy : T} {b : F} {f : First T} {e e' : F}
    {z z' : Fin 8 → F} (ne : e ≠ e') (ha : Verify G H Cx Cy b f e z)
    (hb : Verify G H Cx Cy b f e' z') :
    let w := extract b e e' z z'
    commit G H w.x w.rx = Cx ∧ commit G H w.y w.ry = Cy ∧
    commit G H w.residualOpening.1 w.residualOpening.2 = residual G Cx f b ∧
    commit G H w.zeroOpening.1 w.zeroOpening.2 = residual G Cx f b := by
  let v := fun i => quotient e e' (z i) (z' i)
  have hx : commit G H (v 0) (v 1) = Cx := recover ne ha.xCheck hb.xCheck
  have hy : commit G H (v 2) (v 3) = Cy := recover ne ha.yCheck hb.yCheck
  have hs : commit Cx H (v 0) (v 4) = f.xSq := recover ne ha.xSqCheck hb.xSqCheck
  have hc : commit f.xSq H (v 0) (v 5) = f.xCube := recover ne ha.xCubeCheck hb.xCubeCheck
  have ht : commit Cy H (v 2) (v 6) = f.ySq := recover ne ha.ySqCheck hb.ySqCheck
  have hz : commit G H (0 : F) (v 7) = residual G Cx f b := by
    have h := recover (G := G) (H := H) (u := (0 : F)) (u' := 0) ne
      (by simpa [commit] using ha.zeroCheck) (by simpa [commit] using hb.zeroCheck)
    simpa [v, quotient] using h
  rw [← hx, commit_nested] at hs
  rw [← hs, commit_nested] at hc
  rw [← hy, commit_nested] at ht
  refine ⟨hx, hy, ?_, hz⟩
  change commit G H ((v 2)^2 - (v 0)^3 + 3 * v 0 - b)
    (v 2 * v 3 + v 6 - (v 0 * (v 0 * v 1 + v 4) + v 5) + 3*v 1) = _
  rw [residual, ← ht, ← hc, ← hx]
  simp only [commit, pow_succ, pow_zero, one_mul, sub_smul, add_smul, mul_smul, smul_add]
  abel

/-- Either the returned coordinates satisfy the short Weierstrass equation,
or the extractor returns unequal openings of the same Tom commitment. -/
theorem curve_or_binding {G H Cx Cy : T} {b : F} {f : First T} {e e' : F}
    {z z' : Fin 8 → F} (ne : e ≠ e') (ha : Verify G H Cx Cy b f e z)
    (hb : Verify G H Cx Cy b f e' z') :
    let w := extract b e e' z z'
    w.y^2 = w.x^3 - 3*w.x + b ∨
      (w.residualOpening ≠ w.zeroOpening ∧
        commit G H w.residualOpening.1 w.residualOpening.2 =
          commit G H w.zeroOpening.1 w.zeroOpening.2) := by
  let w := extract b e e' z z'
  by_cases h : w.y^2 = w.x^3 - 3*w.x + b
  · exact Or.inl h
  · obtain ⟨_, _, hres, hzero⟩ := extract_openings ne ha hb
    refine Or.inr ⟨?_, hres.trans hzero.symm⟩
    intro same
    have hs : w.y^2 - w.x^3 + 3*w.x - b = 0 := congrArg Prod.fst same
    exact h (by linear_combination hs)

end DeviceBinding.OnCurve

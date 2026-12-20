-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Point-addition extraction (A.7.2.7.3)

A pair of accepting PAVerify transcripts gives the eight linear equations for the
extracted scalars. An independently supplied opening of C[1] then determines all six
coordinate openings. These give the chord equations or a concrete pair of different
values opening U1 to the same point.
-/

@[expose] public section

namespace DeviceBinding

variable {F Tom : Type*} [Field F] [AddCommGroup Tom] [Module F Tom]

/-- Tom-256 Pedersen commitment on a value and its blinding scalar. -/
def tomCommit (GT HT : Tom) : F × F →ₗ[F] Tom where
  toFun v := v.1 • GT + v.2 • HT
  map_add' x y := by
    change (x.1 + y.1) • GT + (x.2 + y.2) • HT = _
    rw [add_smul, add_smul]
    abel
  map_smul' c x := by
    change (c * x.1) • GT + (c * x.2) • HT = c • (x.1 • GT + x.2 • HT)
    rw [smul_add, mul_smul, mul_smul]

@[simp] theorem tomCommit_apply (GT HT : Tom) (v : F × F) :
    tomCommit GT HT v = v.1 • GT + v.2 • HT := rfl

/-- Two explicitly opened different values yield the same commitment. -/
def TomBindingCollision (GT HT : Tom) (a b : F × F) : Prop :=
  a.1 ≠ b.1 ∧ tomCommit GT HT a = tomCommit GT HT b

structure PACommitments (Tom : Type*) where
  aX : Tom
  aY : Tom
  bX : Tom
  bY : Tom
  sX : Tom
  sY : Tom

namespace PACommitments

variable (C : PACommitments Tom)

def f1 : Tom := C.bX - C.aX
def p1 : Tom := C.bY - C.aY
def p2 : Tom := C.aX + C.bX + C.sX
def f3 : Tom := C.aX - C.sX
def p3 : Tom := C.aY + C.sY

end PACommitments

structure PAAnnouncement (Tom : Type*) where
  Ct : Tom
  T1 : Tom
  T2 : Tom
  T3 : Tom
  T4 : Tom
  T5 : Tom
  T6 : Tom
  U1 : Tom
  U2 : Tom
  U3 : Tom

structure PAResponse (F : Type*) where
  t : F
  rt : F
  f : F
  rf : F
  e1 : F
  e2 : F
  g : F
  rg : F
  e3 : F
  v1 : F
  v2 : F
  v3 : F

/-- The identity check and the eight linear checks in PAVerify. -/
structure PAVerify (GT HT : Tom) (C : PACommitments Tom) (ann : PAAnnouncement Tom)
    (e : F) (z : PAResponse F) : Prop where
  nonidentity : ann.U1 ≠ 0
  checkT1 : tomCommit GT HT (z.t, z.rt) = ann.T1 + e • ann.Ct
  checkT2 : tomCommit GT HT (z.f, z.rf) = ann.T2 + e • C.f1
  checkT3 : z.t • C.f1 + z.e1 • HT = ann.T3 + e • C.p1
  checkT4 : z.t • ann.Ct + z.e2 • HT = ann.T4 + e • C.p2
  checkT5 : tomCommit GT HT (z.g, z.rg) = ann.T5 + e • C.f3
  checkT6 : z.g • ann.Ct + z.e3 • HT = ann.T6 + e • C.p3
  checkU3 : z.v3 • GT = ann.U3 + e • ann.U1
  checkU2 : z.v1 • C.f1 + z.v2 • HT = ann.U2 + e • ann.U1

def paDelta (e0 e1 a b : F) : F := (e1 - e0)⁻¹ * (b - a)

def paExtract (e0 e1 : F) (a b : PAResponse F) : PAResponse F where
  t := paDelta e0 e1 a.t b.t
  rt := paDelta e0 e1 a.rt b.rt
  f := paDelta e0 e1 a.f b.f
  rf := paDelta e0 e1 a.rf b.rf
  e1 := paDelta e0 e1 a.e1 b.e1
  e2 := paDelta e0 e1 a.e2 b.e2
  g := paDelta e0 e1 a.g b.g
  rg := paDelta e0 e1 a.rg b.rg
  e3 := paDelta e0 e1 a.e3 b.e3
  v1 := paDelta e0 e1 a.v1 b.v1
  v2 := paDelta e0 e1 a.v2 b.v2
  v3 := paDelta e0 e1 a.v3 b.v3

/-- Equations obtained by subtracting each of the verifier's two corresponding checks. -/
structure PAExtracted (GT HT : Tom) (C : PACommitments Tom) (ann : PAAnnouncement Tom)
    (w : PAResponse F) : Prop where
  nonidentity : ann.U1 ≠ 0
  openCt : ann.Ct = tomCommit GT HT (w.t, w.rt)
  openF1 : C.f1 = tomCommit GT HT (w.f, w.rf)
  rootP1 : C.p1 = w.t • C.f1 + w.e1 • HT
  rootP2 : C.p2 = w.t • ann.Ct + w.e2 • HT
  openF3 : C.f3 = tomCommit GT HT (w.g, w.rg)
  rootP3 : C.p3 = w.g • ann.Ct + w.e3 • HT
  rootU3 : ann.U1 = w.v3 • GT
  rootU2 : ann.U1 = w.v1 • C.f1 + w.v2 • HT

private theorem pa_extract_line {G H K C : Tom} {e0 e1 x0 x1 y0 y1 : F}
    (hne : e0 ≠ e1)
    (ha : tomCommit G H (x0, y0) = K + e0 • C)
    (hb : tomCommit G H (x1, y1) = K + e1 • C) :
    C = tomCommit G H (paDelta e0 e1 x0 x1, paDelta e0 e1 y0 y1) := by
  have hd : e1 - e0 ≠ 0 := sub_ne_zero.mpr hne.symm
  change C = tomCommit G H ((e1 - e0)⁻¹ • ((x1, y1) - (x0, y0)))
  rw [map_smul, map_sub, ha, hb]
  have hdiff : (K + e1 • C) - (K + e0 • C) = (e1 - e0) • C := by
    rw [sub_smul]
    abel
  rw [hdiff, ← mul_smul, inv_mul_cancel₀ hd, one_smul]

theorem paExtract_equations {GT HT : Tom} {C : PACommitments Tom} {ann : PAAnnouncement Tom}
    {e0 e1 : F} {a b : PAResponse F} (hne : e0 ≠ e1)
    (ha : PAVerify GT HT C ann e0 a) (hb : PAVerify GT HT C ann e1 b) :
    PAExtracted GT HT C ann (paExtract e0 e1 a b) := by
  refine ⟨ha.nonidentity, pa_extract_line hne ha.checkT1 hb.checkT1,
    pa_extract_line hne ha.checkT2 hb.checkT2, pa_extract_line hne ha.checkT3 hb.checkT3,
    pa_extract_line hne ha.checkT4 hb.checkT4, pa_extract_line hne ha.checkT5 hb.checkT5,
    pa_extract_line hne ha.checkT6 hb.checkT6, ?_, pa_extract_line hne ha.checkU2 hb.checkU2⟩
  have hu0 : tomCommit GT HT (a.v3, 0) = ann.U3 + e0 • ann.U1 := by
    simpa using ha.checkU3
  have hu1 : tomCommit GT HT (b.v3, 0) = ann.U3 + e1 • ann.U1 := by
    simpa using hb.checkU3
  simpa [paDelta, paExtract] using pa_extract_line hne hu0 hu1

namespace PAResponse

def f1Opening (w : PAResponse F) : F × F := (w.f, w.rf)
def f3Opening (w : PAResponse F) : F × F := (w.g, w.rg)
def p1Opening (w : PAResponse F) : F × F := (w.t * w.f, w.t * w.rf + w.e1)
def p2Opening (w : PAResponse F) : F × F := (w.t * w.t, w.t * w.rt + w.e2)
def p3Opening (w : PAResponse F) : F × F := (w.g * w.t, w.g * w.rt + w.e3)
def u1Left (w : PAResponse F) : F × F := (w.v3, 0)
def u1Right (w : PAResponse F) : F × F := (w.v1 * w.f, w.v1 * w.rf + w.v2)

end PAResponse

namespace PAExtracted

variable {GT HT : Tom} {C : PACommitments Tom} {ann : PAAnnouncement Tom} {w : PAResponse F}

theorem openP1 (h : PAExtracted GT HT C ann w) : C.p1 = tomCommit GT HT w.p1Opening := by
  rw [h.rootP1, h.openF1]
  simp only [PAResponse.p1Opening, tomCommit_apply, smul_add, mul_smul, add_smul]
  abel

theorem openP2 (h : PAExtracted GT HT C ann w) : C.p2 = tomCommit GT HT w.p2Opening := by
  rw [h.rootP2, h.openCt]
  simp only [PAResponse.p2Opening, tomCommit_apply, smul_add, mul_smul, add_smul]
  abel

theorem openP3 (h : PAExtracted GT HT C ann w) : C.p3 = tomCommit GT HT w.p3Opening := by
  rw [h.rootP3, h.openCt]
  simp only [PAResponse.p3Opening, tomCommit_apply, smul_add, mul_smul, add_smul]
  abel

theorem openU1Left (h : PAExtracted GT HT C ann w) : ann.U1 = tomCommit GT HT w.u1Left := by
  simpa [PAResponse.u1Left] using h.rootU3

theorem openU1Right (h : PAExtracted GT HT C ann w) : ann.U1 = tomCommit GT HT w.u1Right := by
  rw [h.rootU2, h.openF1]
  simp only [PAResponse.u1Right, tomCommit_apply, smul_add, mul_smul, add_smul]
  abel

theorem f_ne_zero_or_collision (h : PAExtracted GT HT C ann w) :
    w.f ≠ 0 ∨ TomBindingCollision GT HT w.u1Left w.u1Right := by
  by_cases hf : w.f = 0
  · right
    refine ⟨?_, h.openU1Left.symm.trans h.openU1Right⟩
    simp only [PAResponse.u1Left, PAResponse.u1Right, hf, mul_zero]
    intro hv
    exact h.nonidentity (by rw [h.rootU3, hv, zero_smul])
  · exact Or.inl hf

end PAExtracted

structure PAOpenings (F : Type*) where
  aX : F × F
  aY : F × F
  bX : F × F
  bY : F × F
  sX : F × F
  sY : F × F

namespace PAOpenings

def pointA (o : PAOpenings F) : F × F := (o.aX.1, o.aY.1)
def pointB (o : PAOpenings F) : F × F := (o.bX.1, o.bY.1)
def pointS (o : PAOpenings F) : F × F := (o.sX.1, o.sY.1)

/-- Coordinate-wise pairs of openings of the same six commitments. -/
def comparisons (o expected : PAOpenings F) : List ((F × F) × (F × F)) :=
  [(o.aX, expected.aX), (o.aY, expected.aY), (o.bX, expected.bX),
    (o.bY, expected.bY), (o.sX, expected.sX), (o.sY, expected.sY)]

end PAOpenings

def paCoordinateOpenings (w : PAResponse F) (yA : F × F) : PAOpenings F :=
  let xA := (3 : F)⁻¹ • (w.p2Opening - w.f1Opening + w.f3Opening)
  ⟨xA, yA, xA + w.f1Opening, yA + w.p1Opening, xA - w.f3Opening, w.p3Opening - yA⟩

structure PAOpens (GT HT : Tom) (C : PACommitments Tom) (o : PAOpenings F) : Prop where
  aX : C.aX = tomCommit GT HT o.aX
  aY : C.aY = tomCommit GT HT o.aY
  bX : C.bX = tomCommit GT HT o.bX
  bY : C.bY = tomCommit GT HT o.bY
  sX : C.sX = tomCommit GT HT o.sX
  sY : C.sY = tomCommit GT HT o.sY

theorem paExtract_coordinates {GT HT : Tom} {C : PACommitments Tom} {ann : PAAnnouncement Tom}
    {w : PAResponse F} {yA : F × F} (h : PAExtracted GT HT C ann w)
    (h3 : (3 : F) ≠ 0) (hyA : C.aY = tomCommit GT HT yA) :
    PAOpens GT HT C (paCoordinateOpenings w yA) := by
  let o := paCoordinateOpenings w yA
  have hF1 : C.f1 = tomCommit GT HT w.f1Opening := h.openF1
  have hF3 : C.f3 = tomCommit GT HT w.f3Opening := h.openF3
  have hsum : C.p2 - C.f1 + C.f3 = (3 : F) • C.aX := by
    simp only [PACommitments.p2, PACommitments.f1, PACommitments.f3,
      show (3 : F) = 1 + 1 + 1 by ring, add_smul, one_smul]
    abel
  have hxA : C.aX = tomCommit GT HT o.aX := by
    change C.aX = tomCommit GT HT ((3 : F)⁻¹ • (w.p2Opening - w.f1Opening + w.f3Opening))
    rw [map_smul, map_add, map_sub, ← h.openP2, ← hF1, ← hF3, hsum, ← mul_smul,
      inv_mul_cancel₀ h3, one_smul]
  refine ⟨hxA, hyA, ?_, ?_, ?_, ?_⟩
  · change C.bX = tomCommit GT HT (o.aX + w.f1Opening)
    rw [map_add, ← hxA, ← hF1, PACommitments.f1]
    abel
  · change C.bY = tomCommit GT HT (yA + w.p1Opening)
    rw [map_add, ← hyA, ← h.openP1, PACommitments.p1]
    abel
  · change C.sX = tomCommit GT HT (o.aX - w.f3Opening)
    rw [map_sub, ← hxA, ← hF3, PACommitments.f3]
    abel
  · change C.sY = tomCommit GT HT (w.p3Opening - yA)
    rw [map_sub, ← h.openP3, ← hyA, PACommitments.p3]
    abel

/-- The affine chord formulas, including the required distinct x coordinates. -/
structure PAChord (A B S : F × F) : Prop where
  xDistinct : A.1 ≠ B.1
  sumX : S.1 = ((B.2 - A.2) / (B.1 - A.1)) ^ 2 - A.1 - B.1
  sumY : S.2 = ((B.2 - A.2) / (B.1 - A.1)) * (A.1 - S.1) - A.2

theorem PAChord.sum_unique {A B S S' : F × F} (h : PAChord A B S) (h' : PAChord A B S') :
    S = S' := by
  have hx := h.sumX.trans h'.sumX.symm
  have hy : S.2 = S'.2 := by rw [h.sumY, h'.sumY, hx]
  exact Prod.ext hx hy

/-- A chord transfers to another set of coordinate openings of the same commitments,
or one of the explicit coordinate comparisons breaks binding. -/
theorem paAlign_chord {GT HT : Tom} {C : PACommitments Tom} {o expected : PAOpenings F}
    (h : PAOpens GT HT C o) (he : PAOpens GT HT C expected)
    (hc : PAChord o.pointA o.pointB o.pointS) :
    PAChord expected.pointA expected.pointB expected.pointS ∨
      ∃ pair ∈ o.comparisons expected, TomBindingCollision GT HT pair.1 pair.2 := by
  by_cases failure : ∃ pair ∈ o.comparisons expected, TomBindingCollision GT HT pair.1 pair.2
  · exact Or.inr failure
  have align (a b : F × F) (hm : (a, b) ∈ o.comparisons expected)
      (hcmt : tomCommit GT HT a = tomCommit GT HT b) : a.1 = b.1 := by
    by_contra hv
    exact failure ⟨(a, b), hm, hv, hcmt⟩
  have haX := align o.aX expected.aX (by simp [PAOpenings.comparisons]) (h.aX.symm.trans he.aX)
  have haY := align o.aY expected.aY (by simp [PAOpenings.comparisons]) (h.aY.symm.trans he.aY)
  have hbX := align o.bX expected.bX (by simp [PAOpenings.comparisons]) (h.bX.symm.trans he.bX)
  have hbY := align o.bY expected.bY (by simp [PAOpenings.comparisons]) (h.bY.symm.trans he.bY)
  have hsX := align o.sX expected.sX (by simp [PAOpenings.comparisons]) (h.sX.symm.trans he.sX)
  have hsY := align o.sY expected.sY (by simp [PAOpenings.comparisons]) (h.sY.symm.trans he.sY)
  have hA : o.pointA = expected.pointA := Prod.ext haX haY
  have hB : o.pointB = expected.pointB := Prod.ext hbX hbY
  have hS : o.pointS = expected.pointS := Prod.ext hsX hsY
  exact Or.inl (by simpa only [hA, hB, hS] using hc)

theorem paCoordinateOpenings_chord {w : PAResponse F} (yA : F × F)
    (h3 : (3 : F) ≠ 0) (hf : w.f ≠ 0) :
    let o := paCoordinateOpenings w yA
    PAChord o.pointA o.pointB o.pointS := by
  let o := paCoordinateOpenings w yA
  have hDx : o.bX.1 - o.aX.1 = w.f := by
    change o.aX.1 + w.f - o.aX.1 = w.f
    ring
  have hDy : o.bY.1 - o.aY.1 = w.t * w.f := by
    change yA.1 + w.t * w.f - yA.1 = w.t * w.f
    ring
  have hSlope : (o.bY.1 - o.aY.1) / (o.bX.1 - o.aX.1) = w.t := by
    rw [hDx, hDy, mul_div_cancel_right₀ _ hf]
  have hTriple : 3 * o.aX.1 = w.t * w.t - w.f + w.g := by
    change 3 * ((3 : F)⁻¹ * (w.t * w.t - w.f + w.g)) = _
    rw [← mul_assoc, mul_inv_cancel₀ h3, one_mul]
  have hSumX : o.aX.1 + o.bX.1 + o.sX.1 = w.t * w.t := by
    change o.aX.1 + (o.aX.1 + w.f) + (o.aX.1 - w.g) = _
    calc
      _ = 3 * o.aX.1 + w.f - w.g := by ring
      _ = _ := by rw [hTriple]; ring
  change PAChord (o.aX.1, o.aY.1) (o.bX.1, o.bY.1) (o.sX.1, o.sY.1)
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    exact hf (by rw [← hDx, hEq, sub_self])
  · change o.sX.1 = ((o.bY.1 - o.aY.1) / (o.bX.1 - o.aX.1)) ^ 2 - o.aX.1 - o.bX.1
    rw [hSlope, pow_two, ← hSumX]
    ring
  · change o.sY.1 = ((o.bY.1 - o.aY.1) / (o.bX.1 - o.aX.1)) * (o.aX.1 - o.sX.1) - o.aY.1
    rw [hSlope]
    change w.g * w.t - yA.1 = w.t * (o.aX.1 - (o.aX.1 - w.g)) - yA.1
    ring

/-- Two accepting PA transcripts and an opening of C[1] determine all coordinate
openings and the chord formulas, or give the displayed pair of openings breaking binding. -/
theorem paExtract_chord {GT HT : Tom} {C : PACommitments Tom} {ann : PAAnnouncement Tom}
    {e0 e1 : F} {a b : PAResponse F} {yA : F × F} (hne : e0 ≠ e1)
    (ha : PAVerify GT HT C ann e0 a) (hb : PAVerify GT HT C ann e1 b)
    (h3 : (3 : F) ≠ 0) (hyA : C.aY = tomCommit GT HT yA) :
    let w := paExtract e0 e1 a b
    let o := paCoordinateOpenings w yA
    PAOpens GT HT C o ∧ PAChord o.pointA o.pointB o.pointS ∨
      TomBindingCollision GT HT w.u1Left w.u1Right := by
  have h := paExtract_equations hne ha hb
  exact h.f_ne_zero_or_collision.imp
    (fun hf => ⟨paExtract_coordinates h h3 hyA, paCoordinateOpenings_chord yA h3 hf⟩) id

end DeviceBinding

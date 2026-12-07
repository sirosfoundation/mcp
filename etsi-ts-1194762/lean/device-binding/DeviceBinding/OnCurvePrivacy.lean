-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ParsedVerifier
import VCVio.OracleComp.Constructions.SampleableType.Measure
import Mathlib.Tactic.FinCases

/-! # A fixed-challenge on-curve transcript

The simulator samples the three auxiliary commitments as uniform multiples of
`HT`, then derives the exact on-curve announcements from uniform responses.
The change of coins used to compare the distributions is a triangular
bijection. It uses existence of a scalar relating the two generators, while
the simulator uses only the public generators and commitments.
-/

namespace DeviceBinding.OnCurve

open OracleComp OracleSpec

variable {Tom : Type} [AddCommGroup Tom] [Module TomScalar Tom]

private abbrev Auxiliary := Fin 3 → TomScalar
private abbrev Responses := Fin 8 → TomScalar

private def announce (G H Cx Cy : Tom) (C : Fin 3 → Tom) (a : Responses) : Fin 6 → Tom :=
  ![commit G H (a 0) (a 1), commit G H (a 2) (a 3), commit Cx H (a 0) (a 4),
    commit (C 0) H (a 0) (a 5), commit Cy H (a 2) (a 6), a 7 • H]

private def first (C : Fin 3 → Tom) (A : Fin 6 → Tom) : First Tom := ⟨C 0, C 1, C 2, A⟩

private def targets (G Cx Cy : Tom) (b : TomScalar) (C : Fin 3 → Tom) : Fin 6 → Tom :=
  ![Cx, Cy, C 0, C 1, C 2, residual G Cx (first C (fun _ => 0)) b]

private def values (x y : TomScalar) : Auxiliary := ![x ^ 2, x ^ 3, y ^ 2]

private def witness (x y rx ry : TomScalar) (r : Auxiliary) : Responses :=
  ![x, rx, y, ry, r 0 - x * rx, r 1 - x * r 0, r 2 - y * ry, r 2 - r 1 + 3 * rx]

/-- The projectable transcript contains the exact on-curve announcement and
response used by the parsed verifier. -/
abbrev LocalTranscript (Tom : Type) := First Tom × (Fin 8 → TomScalar)

/-- The on-curve first message and held response function use the same
prepared commitments and masks for every challenge. -/
abbrev Prepared (Tom : Type) := First Tom × (TomScalar → Fin 8 → TomScalar)

/-- The uniform coins and first message from `OnCurveCommit`, before
learning its field challenge. -/
noncomputable def prepare (G H Cx Cy : Tom) (x y rx ry : TomScalar) : ProbComp (Prepared Tom) :=
  (fun (ra : Auxiliary × Responses) =>
    let C := fun i => commit G H (values x y i) (ra.1 i)
    let w := witness x y rx ry ra.1
    (first C (announce G H Cx Cy C ra.2), fun e => ra.2 + e • w)) <$> ($ᵗ (Auxiliary × Responses))

/-- Release the exact `sigma_respond` result for the chosen challenge. -/
def finalize (e : TomScalar) (ready : Prepared Tom) : LocalTranscript Tom := (ready.1, ready.2 e)

/-- The uniform masks and exact `OnCurveCommit` and `sigma_respond`
procedure at a fixed challenge. -/
noncomputable def localReal (G H Cx Cy : Tom) (x y rx ry e : TomScalar) : ProbComp (LocalTranscript Tom) :=
  finalize e <$> prepare G H Cx Cy x y rx ry

private def localPublic (G H Cx Cy : Tom) (b e : TomScalar) (rz : Auxiliary × Responses) :
    LocalTranscript Tom :=
  let C := fun i => rz.1 i • H
  let A := fun i => announce G H Cx Cy C rz.2 i - e • targets G Cx Cy b C i
  (first C A, rz.2)

/-- The sampler uses the public commitments and the fixed on-curve challenge. -/
noncomputable def localSim (G H Cx Cy : Tom) (b e : TomScalar) : ProbComp (LocalTranscript Tom) :=
  localPublic G H Cx Cy b e <$> ($ᵗ (Auxiliary × Responses))

private theorem nested (G H : Tom) (x r v s : TomScalar) :
    commit (commit G H x r) H v s = commit G H (v * x) (v * r + s) := by
  simp only [commit, smul_add, mul_smul, add_smul]
  abel

private theorem witness_targets (G H Cx Cy : Tom) (b x y rx ry : TomScalar) (r : Auxiliary)
    (hx : Cx = commit G H x rx) (hy : Cy = commit G H y ry)
    (hcurve : y ^ 2 = x ^ 3 - 3 * x + b) :
    let C := fun i => commit G H (values x y i) (r i)
    announce G H Cx Cy C (witness x y rx ry r) = targets G Cx Cy b C := by
  funext i
  fin_cases i
  · exact hx.symm
  · exact hy.symm
  · change commit Cx H x (r 0 - x * rx) = commit G H (x ^ 2) (r 0)
    rw [hx, nested]
    congr 1 <;> ring
  · change commit (commit G H (x ^ 2) (r 0)) H x (r 1 - x * r 0) = commit G H (x ^ 3) (r 1)
    rw [nested]
    congr 1 <;> ring
  · change commit Cy H y (r 2 - y * ry) = commit G H (y ^ 2) (r 2)
    rw [hy, nested]
    congr 1 <;> ring
  · change (r 2 - r 1 + 3 * rx) • H =
      commit G H (y ^ 2) (r 2) - commit G H (x ^ 3) (r 1) + (3 : TomScalar) • Cx - b • G
    rw [hx, hcurve]
    simp only [commit, smul_add, mul_smul, add_smul, sub_smul]
    abel

private theorem announce_shift (G H Cx Cy : Tom) (C : Fin 3 → Tom) (e : TomScalar)
    (a w : Responses) (i : Fin 6) :
    announce G H Cx Cy C (a + e • w) i =
      announce G H Cx Cy C a i + e • announce G H Cx Cy C w i := by
  fin_cases i <;>
    simp [announce, commit, Pi.add_apply, Pi.smul_apply, smul_add, add_smul, mul_smul] <;> abel

/-- For a valid curve opening, the actual transcript has the exact simulator's
law at every fixed challenge. Having `G = g • H` expresses the usual cyclic
Tom group relation. The simulator does not use `g`. -/
theorem localReal_sim (G H Cx Cy : Tom) (b x y rx ry e : TomScalar)
    (hspan : ∃ g : TomScalar, G = g • H) (hx : Cx = commit G H x rx) (hy : Cy = commit G H y ry)
    (hcurve : y ^ 2 = x ^ 3 - 3 * x + b) :
    localReal G H Cx Cy x y rx ry e =ᵈ localSim G H Cx Cy b e := by
  obtain ⟨g, hg⟩ := hspan
  let offset : Auxiliary := fun i => values x y i * g
  let w := witness x y rx ry
  let shift : (Auxiliary × Responses) ≃ (Auxiliary × Responses) :=
    ⟨fun (r,a) => (r + offset, a + e • w r), fun (r,z) => (r - offset, z - e • w (r - offset)),
      by intro ⟨r,a⟩; simp, by intro ⟨r,z⟩; simp⟩
  rw [localReal, prepare, Functor.map_map]
  unfold localSim
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective shift.bijective).map
    (localPublic G H Cx Cy b e)
  rw [Functor.map_map] at h
  convert h using 2
  funext mask
  rcases mask with ⟨r, a⟩
  let C := fun i => commit G H (values x y i) (r i)
  have hC : (fun i => (r + offset) i • H) = C := by
    funext i
    simp only [C, offset, hg, commit, Pi.add_apply, add_smul, mul_smul]
    abel
  change (first C (announce G H Cx Cy C a), a + e • w r) =
    (first (fun i => (r + offset) i • H)
      (fun i => announce G H Cx Cy (fun i => (r + offset) i • H) (a + e • w r) i -
        e • targets G Cx Cy b (fun i => (r + offset) i • H) i), a + e • w r)
  rw [hC]
  congr 2
  funext i
  rw [announce_shift]
  have ht := congrFun (witness_targets G H Cx Cy b x y rx ry r hx hy hcurve) i
  change announce G H Cx Cy C (w r) i = targets G Cx Cy b C i at ht
  rw [ht, add_sub_cancel_right]

/-- Every simulated on-curve transcript satisfies the parsed verifier equations. -/
theorem localSim_verify {G H Cx Cy : Tom} {b e : TomScalar} {out : LocalTranscript Tom}
    (ho : out ∈ support (localSim G H Cx Cy b e)) : Verify G H Cx Cy b out.1 e out.2 := by
  rw [localSim, support_map] at ho
  obtain ⟨⟨r, z⟩, _, rfl⟩ := ho
  constructor <;> exact (sub_add_cancel ..).symm

end DeviceBinding.OnCurve

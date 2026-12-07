-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ParsedVerifier
import VCVio.OracleComp.Constructions.SampleableType.Measure
import Mathlib.Tactic.FinCases

/-! # A fixed-challenge point-addition transcript

For an honest finite non-exceptional chord, a uniform slope commitment and a
uniform nonzero `U1` can replace the actual prover values. A translation of
the twelve masks then turns the exact verifier equations into a simulator.
-/

namespace DeviceBinding.PointAdditionPrivacy

open OracleComp OracleSpec

variable {Tom : Type} [AddCommGroup Tom] [Module TomScalar Tom]

private abbrev Masks := Fin 12 → TomScalar
private abbrev NZ := {x : TomScalar // x ≠ 0}
private abbrev Coins := (TomScalar × NZ) × Masks

private noncomputable instance : SampleableType NZ :=
  let _ : Nonempty NZ := ⟨⟨1, one_ne_zero⟩⟩
  SampleableType.ofFintype NZ

private def f (o : PAOpenings TomScalar) : TomScalar := o.bX.1 - o.aX.1
private def slope (o : PAOpenings TomScalar) : TomScalar := (o.bY.1 - o.aY.1) / f o
private def g (o : PAOpenings TomScalar) : TomScalar := o.aX.1 - o.sX.1

private def witness (o : PAOpenings TomScalar) (rt beta : TomScalar) : Masks :=
  let rf := o.bX.2 - o.aX.2
  ![slope o, rt, f o, rf, o.bY.2 - o.aY.2 - rf * slope o,
    o.aX.2 + o.bX.2 + o.sX.2 - rt * slope o, g o, o.aX.2 - o.sX.2,
    o.aY.2 + o.sY.2 - rt * g o, beta, -(beta * rf), beta * f o]

private def response (a : Masks) : PAResponse TomScalar :=
  ⟨a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11⟩

private def linear (GT HT : Tom) (C : PACommitments Tom) (Ct : Tom) (a : Masks) : Fin 8 → Tom :=
  ![tomCommit GT HT (a 0, a 1), tomCommit GT HT (a 2, a 3), a 0 • C.f1 + a 4 • HT,
    a 0 • Ct + a 5 • HT, tomCommit GT HT (a 6, a 7), a 6 • Ct + a 8 • HT,
    a 9 • C.f1 + a 10 • HT, a 11 • GT]

private def targets (C : PACommitments Tom) (Ct U1 : Tom) : Fin 8 → Tom :=
  ![Ct, C.f1, C.p1, C.p2, C.f3, C.p3, U1, U1]

private def announcement (Ct U1 : Tom) (a : Fin 8 → Tom) : PAAnnouncement Tom :=
  ⟨Ct, a 0, a 1, a 2, a 3, a 4, a 5, U1, a 6, a 7⟩

/-- The locally released exact PA announcement and response. -/
abbrev Transcript (Tom : Type) := PAAnnouncement Tom × PAResponse TomScalar

/-- A fixed first message with the honest response available at the chosen challenge. -/
abbrev Prepared (Tom : Type) := PAAnnouncement Tom × (TomScalar → PAResponse TomScalar)

/-- The PA commitment on the finite non-exceptional branch, before the challenge. -/
noncomputable def prepare (GT HT : Tom) (C : PACommitments Tom) (o : PAOpenings TomScalar) :
    ProbComp (Prepared Tom) :=
  (fun r : Coins =>
    let Ct := tomCommit GT HT (slope o, r.1.1)
    let U1 := (r.1.2.val * f o) • GT
    (announcement Ct U1 (linear GT HT C Ct r.2), fun e => response (r.2 + e • witness o r.1.1 r.1.2.val))) <$>
      ($ᵗ Coins)

/-- Release the honest response for one field challenge without changing the first message. -/
def finalize (e : TomScalar) (ready : Prepared Tom) : Transcript Tom := (ready.1, ready.2 e)

/-- The PA commitment and response on the finite non-exceptional branch. -/
noncomputable def real (GT HT : Tom) (C : PACommitments Tom) (o : PAOpenings TomScalar) (e : TomScalar) :
    ProbComp (Transcript Tom) := finalize e <$> prepare GT HT C o

private def publicAt (GT HT : Tom) (C : PACommitments Tom) (e : TomScalar) (r : Coins) : Transcript Tom :=
  let Ct := r.1.1 • HT
  let U1 := r.1.2.val • GT
  (announcement Ct U1 (fun i => linear GT HT C Ct r.2 i - e • targets C Ct U1 i), response r.2)

/-- Sample the fixed-challenge verifier transcript from the public point
commitments alone. -/
noncomputable def sim (GT HT : Tom) (C : PACommitments Tom) (e : TomScalar) : ProbComp (Transcript Tom) :=
  publicAt GT HT C e <$> ($ᵗ Coins)

private theorem nested (GT HT : Tom) (v r a u : TomScalar) :
    a • tomCommit GT HT (v, r) + u • HT = tomCommit GT HT (a * v, a * r + u) := by
  simp only [tomCommit_apply, smul_add, mul_smul, add_smul]
  abel

private theorem witness_targets (GT HT : Tom) (C : PACommitments Tom) (o : PAOpenings TomScalar)
    (rt beta : TomScalar) (ho : PAOpens GT HT C o)
    (hc : PAChord o.pointA o.pointB o.pointS) :
    let Ct := tomCommit GT HT (slope o, rt)
    let U1 := (beta * f o) • GT
    linear GT HT C Ct (witness o rt beta) = targets C Ct U1 := by
  have hf : f o ≠ 0 := sub_ne_zero.mpr hc.xDistinct.symm
  have hxy : slope o * f o = o.bY.1 - o.aY.1 := div_mul_cancel₀ _ hf
  have hx : o.sX.1 = slope o ^ 2 - o.aX.1 - o.bX.1 := hc.sumX
  have hy : o.sY.1 = slope o * g o - o.aY.1 := hc.sumY
  have hf1 : C.f1 = tomCommit GT HT (f o, o.bX.2 - o.aX.2) := by
    rw [PACommitments.f1, ho.bX, ho.aX, ← map_sub]
    rfl
  funext i
  fin_cases i
  · rfl
  · exact hf1.symm
  · change slope o • C.f1 + (o.bY.2 - o.aY.2 - (o.bX.2 - o.aX.2) * slope o) • HT = C.p1
    rw [hf1, nested, hxy, PACommitments.p1, ho.bY, ho.aY, ← map_sub]
    congr 1
    apply Prod.ext
    · rfl
    · dsimp
      ring
  · change slope o • tomCommit GT HT (slope o, rt) +
      (o.aX.2 + o.bX.2 + o.sX.2 - rt * slope o) • HT = C.p2
    rw [nested, PACommitments.p2, ho.aX, ho.bX, ho.sX, ← map_add, ← map_add]
    congr 1
    apply Prod.ext
    · dsimp
      rw [hx]
      ring
    · dsimp
      ring
  · change tomCommit GT HT (g o, o.aX.2 - o.sX.2) = C.f3
    rw [PACommitments.f3, ho.aX, ho.sX, ← map_sub]
    rfl
  · change g o • tomCommit GT HT (slope o, rt) + (o.aY.2 + o.sY.2 - rt * g o) • HT = C.p3
    rw [nested, PACommitments.p3, ho.aY, ho.sY, ← map_add]
    congr 1
    apply Prod.ext
    · dsimp
      rw [hy]
      ring
    · dsimp
      ring
  · change beta • C.f1 + (-(beta * (o.bX.2 - o.aX.2))) • HT = (beta * f o) • GT
    rw [hf1, nested]
    simp
  · rfl

private theorem linear_shift (GT HT : Tom) (C : PACommitments Tom) (Ct : Tom) (e : TomScalar)
    (a w : Masks) (i : Fin 8) :
    linear GT HT C Ct (a + e • w) i = linear GT HT C Ct a i + e • linear GT HT C Ct w i := by
  fin_cases i <;> simp [linear, Pi.add_apply, Pi.smul_apply, smul_add, add_smul, mul_smul] <;> abel

private def scaleNZ (f : TomScalar) (hf : f ≠ 0) : Equiv.Perm NZ :=
  ⟨fun x => ⟨x.val * f, mul_ne_zero x.property hf⟩,
   fun x => ⟨x.val / f, div_ne_zero x.property hf⟩,
   fun _ => Subtype.ext (mul_div_cancel_right₀ _ hf),
   fun _ => Subtype.ext (div_mul_cancel₀ _ hf)⟩

/-- The exact fixed-challenge transcript of PACommit/PARespond equals the
public simulator for the same valid chord and commitments. The usual cyclic
Tom generator relation is used only to compare the coins. -/
theorem real_sim (GT HT : Tom) (C : PACommitments Tom) (o : PAOpenings TomScalar) (e : TomScalar)
    (ho : PAOpens GT HT C o) (hc : PAChord o.pointA o.pointB o.pointS)
    (hspan : ∃ h : TomScalar, GT = h • HT) : real GT HT C o e =ᵈ sim GT HT C e := by
  obtain ⟨h, hg⟩ := hspan
  let rtBeta : Equiv.Perm (TomScalar × NZ) :=
    Equiv.prodCongr (Equiv.addRight (slope o * h)) (scaleNZ (f o) (sub_ne_zero.mpr hc.xDistinct.symm))
  let w (p : TomScalar × NZ) := witness o p.1 p.2.val
  let shift : Equiv.Perm Coins :=
    ⟨fun (p,a) => (rtBeta p, a + e • w p),
      fun (p,z) => (rtBeta.symm p, z - e • w (rtBeta.symm p)),
      by intro ⟨p,a⟩; simp, by intro ⟨p,z⟩; simp⟩
  rw [real, prepare, Functor.map_map]
  unfold sim
  have hsample := (SampleableType.map_uniformSample_evalDistEq_of_bijective shift.bijective).map (publicAt GT HT C e)
  rw [Functor.map_map] at hsample
  convert hsample using 2
  funext coins
  rcases coins with ⟨⟨rt, beta⟩, a⟩
  let Ct := tomCommit GT HT (slope o, rt)
  let U1 := (beta.val * f o) • GT
  let z := a + e • witness o rt beta.val
  have hCt : (rt + slope o * h) • HT = Ct := by
    simp only [Ct, hg, tomCommit_apply, add_smul, mul_smul]
    exact add_comm ..
  change (announcement Ct U1 (linear GT HT C Ct a), response z) =
    (announcement ((rt + slope o * h) • HT) U1
      (fun i => linear GT HT C ((rt + slope o * h) • HT) z i -
        e • targets C ((rt + slope o * h) • HT) U1 i), response z)
  rw [hCt]
  congr 2
  funext i
  dsimp only [z]
  rw [linear_shift]
  have he := congrFun (witness_targets GT HT C o rt beta.val ho hc) i
  change linear GT HT C Ct (witness o rt beta.val) i = targets C Ct U1 i at he
  rw [he, add_sub_cancel_right]

/-- Every sample of the fixed-challenge simulator satisfies `PAVerify`. -/
theorem sim_verify {GT HT : Tom} {C : PACommitments Tom} {e : TomScalar} (hGT : GT ≠ 0)
    {out : Transcript Tom} (ho : out ∈ support (sim GT HT C e)) : PAVerify GT HT C out.1 e out.2 := by
  rw [sim, support_map] at ho
  obtain ⟨⟨⟨r, beta⟩, a⟩, _, rfl⟩ := ho
  constructor
  · exact smul_ne_zero beta.property hGT
  all_goals exact (sub_add_cancel ..).symm

end DeviceBinding.PointAdditionPrivacy

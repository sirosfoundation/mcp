-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PSHonest
import Socket.Credential.IndependentProduct

/-! # Exact simulation of one fresh PS transcript

First sample a mask and announce the masked representation and the
two blinded signature points. A fresh oracle row then supplies its
challenge. Retain the query, answer and proof in the view. The
simulator works backwards, using only the public statement, public
generators and parameters. It does not evaluate a discrete logarithm.
This is a distributional result for one fresh query. -/

namespace Socket.Credential.PS

open Star OracleComp OracleSpec

variable {F G H GT Context Ω : Type} {L N D : ℕ}

theorem uniform_bind {V W : Type} [SampleableType V] (f : Equiv.Perm V)
    (k : V → ProbComp W) :
    (do let a ← $ᵗ V; k (f a)) =ᵈ ($ᵗ V >>= k) := by
  have E := (SampleableType.map_uniformSample_evalDistEq_of_bijective f.bijective).bind_left k
  rw [bind_map_left] at E
  exact E

variable [Field F] [AddCommGroup G] [Module F G]

/-- The simulator samples an arbitrary nonzero first point and an
independent multiple of it. -/
def freshPoints (base : G) (r : Fˣ) (z : F) : Signature G :=
  ((r : F) • base,z • (r : F) • base)

theorem shift (base : G) (σ : Signature G) (nz : σ.1 ≠ 0)
    (gen : Function.Surjective fun a : F => a • base) :
    ∃ (u : Fˣ) (d : F), ∀ (r : Fˣ) (t : F),
      blind σ (r : F) t = freshPoints base (r * u) (d + t) := by
  obtain ⟨u,hu⟩ := gen σ.1
  obtain ⟨z,hz⟩ := gen σ.2
  change u • base = σ.1 at hu
  change z • base = σ.2 at hz
  have h : u ≠ 0 := by
    intro he
    exact nz (by rw [← hu,he,zero_smul])
  refine ⟨Units.mk0 u h,z * u⁻¹,fun r t => ?_⟩
  have second : (z * u⁻¹) • σ.1 = σ.2 := by
    rw [mul_smul,← hu,inv_smul_smul₀ h,hz]
  simp only [blind,freshPoints,Units.val_mul,Units.val_mk0,mul_smul,hu]
  rw [smul_comm (z * u⁻¹ + t) (r : F),add_smul,second]

variable [SampleableType F] [SampleableType Fˣ]

theorem points_law (base : G) (σ : Signature G) (nz : σ.1 ≠ 0)
    (gen : Function.Surjective fun a : F => a • base) (k : Signature G → ProbComp Ω) :
    (do let r ← $ᵗ Fˣ; let t ← $ᵗ F; k (blind σ (r : F) t)) =ᵈ
      (do let r ← $ᵗ Fˣ; let z ← $ᵗ F; k (freshPoints base r z)) := by
  obtain ⟨u,d,eq⟩ := shift base σ nz gen
  refine EvalDistEq.trans ?_ (uniform_bind (Equiv.mulRight u)
    (fun r => $ᵗ F >>= fun z => k (freshPoints base r z)))
  apply EvalDistEq.bind_right
  intro r
  simp only [eq]
  exact uniform_bind (Equiv.addLeft d) (fun z => k (freshPoints base (r*u) z))

variable [AddCommGroup H] [Module F H] [AddCommGroup GT] [Module F GT] [DecidableEq G]
    (e : G →ₗ[F] H →ₗ[F] GT) (g : H) (pg : PedGens G)
    (x : Statement F G H Context L N D) (answer : ProbComp Ω) (scalar : Ω → F)

abbrev Transcript (F G GT Ω : Type) (L N D : ℕ) :=
  First F G GT N D × Ω × Proof F G L N

def real (σ : Signature G) (m : Fin L → F) (opening : Fin N → F) :
    ProbComp (Transcript F G GT Ω L N D) := do
  let r ← $ᵗ Fˣ
  let t ← $ᵗ F
  let mask ← $ᵗ (Secrets F L N)
  let a := blind σ (r : F) t
  let first := announcement e g pg x a mask
  let ω ← answer
  pure (first,ω,respond a mask (m,t,opening) (scalar ω))

def finish (a : Signature G) : ProbComp (Transcript F G GT Ω L N D) := do
  let ω ← answer
  let response ← $ᵗ (Secrets F L N)
  let π := (⟨a,scalar ω,response⟩ : Proof F G L N)
  pure ((fs e g pg).firstMsg x π,ω,π)

def simulator (base : G) : ProbComp (Transcript F G GT Ω L N D) := do
  let r ← $ᵗ Fˣ
  let z ← $ᵗ F
  finish e g pg x answer scalar (freshPoints base r z)

omit [SampleableType Fˣ] in
theorem response_law {σ : Signature G} {m : Fin L → F} {opening : Fin N → F}
    (ok : Admitted e g pg x σ m opening) (r : Fˣ) (t : F) :
    (do
      let mask ← $ᵗ (Secrets F L N)
      let ω ← answer
      pure (announcement e g pg x (blind σ (r : F) t) mask,ω,
        respond (blind σ (r : F) t) mask (m,t,opening) (scalar ω))) =ᵈ
      finish e g pg x answer scalar (blind σ (r : F) t) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  unfold finish
  apply EvalDistEq.bind_right
  intro ω
  let w : Secrets F L N := (m,t,opening)
  let k := fun z : Secrets F L N =>
    let π : Proof F G L N := ⟨blind σ (r : F) t,scalar ω,z⟩
    (pure ((fs e g pg).firstMsg x π,ω,π) : ProbComp _)
  refine EvalDistEq.trans ?_ (uniform_bind (Equiv.addRight (scalar ω • w)) k)
  apply EvalDistEq.bind_right
  intro mask
  rw [← agreed_first e g pg x t mask ok r.ne_zero (scalar ω)]
  rfl

/-- Arbitrary independent reply law, including a wide word which the
verifier reduces to a scalar. The reply itself remains observable. -/
theorem fresh_query {σ : Signature G} {m : Fin L → F} {opening : Fin N → F}
    (base : G) (gen : Function.Surjective fun a : F => a • base)
    (ok : Admitted e g pg x σ m opening) :
    real e g pg x answer scalar σ m opening =ᵈ simulator e g pg x answer scalar base := by
  refine EvalDistEq.trans ?_ (points_law base σ ok.valid.1 gen (finish e g pg x answer scalar))
  exact EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun t =>
    response_law e g pg x answer scalar ok r t

end Socket.Credential.PS

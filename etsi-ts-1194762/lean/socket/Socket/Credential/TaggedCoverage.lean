-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedAttempt

/-! # Local privacy costs for a public preparation and an existing table

The installer supplies two separate program identities, one for the
real schedule and one for the public simulator. Only the two local
fresh laws are compared. There is one cover for both roles. Its size
is fixed before sampling the blinded commitments. -/
namespace Socket.Credential.Tagged
open OracleComp OracleSpec ENNReal MeasureTheory

variable {T U A B H R O Ω V : Type} [DecidableEq H] [SampleableType R]
    (σ : Cache H R) (join : A → B → Option O)
    (c : Role T A H R) (p : Role U B H R)

theorem local_bound (rc : c.Readback) (rp : p.Readback) (sep : c.Apart p)
    (hc : c.Clear σ) (hp : p.Clear σ)
    (sc : ProbComp A) (sp : ProbComp B) {ε δ : ℝ≥0∞}
    (core : Session.tv c.fresh sc ≤ ε) (plugin : Session.tv p.fresh sp ≤ δ) :
    Session.tv (play σ join c p) (simulate σ join c.cell p.cell sc sp) ≤ ε + δ := by
  let : MeasurableSpace (Result H R O) := ⊤
  rw [Session.tv,measureETVDist_congr (factor σ join c p rc rp sep hc hp) EvalDistEq.rfl]
  exact Independent.distance_bind _ _ _ _ core fun a =>
    (Session.postprocess _ _ (fun b => pure (assemble σ join c.cell p.cell a b))).trans plugin

/-- Two permitted schedules at a fixed preparation. The public gate
can stop the wallet immediately. Otherwise the core and plugin draws
are independent given the preparation, with both queries on one cache.
The new simulator must equal the public program for this same front. -/
inductive Installation (σ : Cache H R) (ε δ : ℝ≥0∞)
    (live publicRun : ProbComp (Result H R O)) : Prop
  | stop (real : live = pure (none,σ)) (sim : publicRun = pure (none,σ))
  | pair {T U A B : Type} (c : Role T A H R) (p : Role U B H R) (pack : A → B → Option O)
      (sc : ProbComp A) (sp : ProbComp B)
      (real : live = play σ pack c p)
      (sim : publicRun = simulate σ pack c.cell p.cell sc sp)
      (rc : c.Readback) (rp : p.Readback) (sep : c.Apart p)
      (hc : c.Clear σ) (hp : p.Clear σ)
      (core : Session.tv c.fresh sc ≤ ε) (plugin : Session.tv p.fresh sp ≤ δ)

theorem exact_local {Z : Type} {a b : ProbComp Z} (law : a =ᵈ b) :
    Session.tv a b ≤ 0 := by
  let : MeasurableSpace Z := ⊤
  rw [Session.tv,measureETVDist_congr law EvalDistEq.rfl,measureETVDist_self]

theorem Installation.bound {ε δ : ℝ≥0∞} {live publicRun : ProbComp (Result H R O)}
    (i : Installation σ ε δ live publicRun) : Session.tv live publicRun ≤ ε + δ := by
  cases i with
  | stop a b => rw [a,b,Session.same]; exact zero_le
  | pair c p pack sc sp a b rc rp sep hc hp h₁ h₂ =>
    rw [a,b]
    exact local_bound _ _ _ _ rc rp sep hc hp sc sp h₁ h₂

/-- The measured outcomes include the final table and any pre- or
post-read rejection. Old addresses may force arbitrary behavior on the
charged event. The honest program still reads the actual old replies. -/
theorem covered (coins : ProbComp Ω) (actual : Ω → V) (front : ProbComp V)
    (live : Ω → ProbComp (Result H R O)) (sim : V → ProbComp (Result H R O))
    (old : Finset H) (names : H → V → Prop) (β ε δ : ℝ≥0∞)
    (hide : actual <$> coins =ᵈ front)
    (small : ∀ a ∈ old, Pr{let r ← coins}[names a (actual r)] ≤ β)
    (install : ∀ r, (∀ a ∈ old, ¬ names a (actual r)) →
      Installation σ ε δ (live r) (sim (actual r))) :
    Session.tv (coins >>= live) (front >>= sim) ≤ (old.card : ℝ≥0∞) * β + (ε + δ) := by
  classical
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSpace (Result H R O) := ⊤
  let bad : Set Ω := {r | ∃ a ∈ old, names a (actual r)}
  have h := hide.bind_left sim
  rw [bind_map_left] at h
  rw [Session.tv,measureETVDist_congr EvalDistEq.rfl h.symm]
  refine (measureETVDist_bind_bind_le_of_bad coins live (fun r => sim (actual r))
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete
    (ε + δ) (ae_of_all _ fun r hr => (install r
      (fun a ha hit => hr ⟨a,ha,hit⟩)).bound σ)).trans ?_
  rw [← prEvent_eq_evalDist coins (fun r => ∃ a ∈ old, names a (actual r))
      Measurable.of_discrete]
  exact add_le_add (prEvent_exists_finset_le_card_mul _ _ _ small)
    (mul_le_of_le_one_right' (evalDist_apply_le_one coins _))

end Socket.Credential.Tagged

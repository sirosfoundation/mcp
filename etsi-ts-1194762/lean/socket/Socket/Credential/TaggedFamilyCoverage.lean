-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedFamilyPrivacy

/-! # Public preparations and a common prior table

The public simulator is fixed before sampling the preparation. Conditional
on a clear preparation, the provider supplies the actual programs and
only per-role fresh simulation bounds. One exceptional event covers the
whole family, even if several roles depend on the same blinded coordinate.
-/

namespace Socket.Credential.TaggedFamily
open OracleComp OracleSpec ENNReal MeasureTheory
open Tagged (Result Role)

variable {n : ℕ} {H R O Ω V : Type} [DecidableEq H] [SampleableType R]

inductive Installation (σ : Cache H R) (ε : Fin n → ℝ≥0∞)
    (live publicRun : ProbComp (Result H R O)) : Prop
  | stop (real : live =ᵈ (pure (none,σ) : ProbComp _))
      (sim : publicRun =ᵈ (pure (none,σ) : ProbComp _))
  | family {T A : Fin n → Type} (roles : ∀ i, Role (T i) (A i) H R)
      (pack : (∀ i, A i) → Option O) (models : ∀ i, ProbComp (A i))
      (real : live =ᵈ play σ pack roles)
      (sim : publicRun =ᵈ simulate σ pack (fun i => (roles i).cell) models)
      (read : ∀ i, (roles i).Readback) (sep : Apart roles)
      (clear : ∀ i, (roles i).Clear σ)
      (each : ∀ i, Session.tv (roles i).fresh (models i) ≤ ε i)

variable (σ : Cache H R) (ε : Fin n → ℝ≥0∞)

theorem Installation.bound {live publicRun : ProbComp (Result H R O)}
    (i : Installation σ ε live publicRun) : Session.tv live publicRun ≤ ∑ j, ε j := by
  let : MeasurableSpace (Result H R O) := ⊤
  cases i with
  | stop a b => exact (Tagged.exact_local (a.trans b.symm)).trans zero_le
  | family roles pack models a b rc sep clear each =>
    rw [Session.tv,measureETVDist_congr a b]
    exact local_bound roles σ pack rc sep clear models ε each

variable (coins : ProbComp Ω) (actual : Ω → V) (front : ProbComp V)
    (live : Ω → ProbComp (Result H R O)) (sim : V → ProbComp (Result H R O))

/-- The measured outcomes include the failure bit and the entire table.
The preparation allowance and the exceptional probability are paid once. -/
theorem except_bad (bad : Ω → Prop) (δ : ℝ≥0∞) (hide : Session.tv (actual <$> coins) front ≤ δ)
    (install : ∀ r ∈ support coins, ¬ bad r → Installation σ ε (live r) (sim (actual r))) :
    Session.tv (coins >>= live) (front >>= sim) ≤
      Pr{let r ← coins}[bad r] + (∑ i, ε i) + δ := by
  classical
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSpace (Result H R O) := ⊤
  refine (measureETVDist_triangle _ ((actual <$> coins) >>= sim) _).trans
    (add_le_add ?_ ((Session.postprocess _ _ _).trans hide))
  rw [bind_map_left]
  refine (measureETVDist_bind_bind_le_of_bad coins live (fun r => sim (actual r))
    Measurable.of_discrete Measurable.of_discrete (bad := {r | bad r}) MeasurableSet.of_discrete
    (∑ i, ε i) (ae_evalDist_of_forall_mem_support coins
      (fun r hr good => (install r hr good).bound σ ε))).trans ?_
  rw [← prEvent_eq_evalDist coins bad Measurable.of_discrete]
  exact add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_le_one coins _))

theorem covered (old : Finset H) (names : H → V → Prop) (β δ : ℝ≥0∞)
    (hide : Session.tv (actual <$> coins) front ≤ δ)
    (small : ∀ a ∈ old, Pr{let r ← coins}[names a (actual r)] ≤ β)
    (install : ∀ r ∈ support coins, (∀ a ∈ old, ¬ names a (actual r)) →
      Installation σ ε (live r) (sim (actual r))) :
    Session.tv (coins >>= live) (front >>= sim) ≤
      (old.card : ℝ≥0∞) * β + (∑ i, ε i) + δ := by
  refine (except_bad σ ε coins actual front live sim (fun r => ∃ a ∈ old, names a (actual r))
    δ hide (fun r hr h => install r hr (fun a ha hit => h ⟨a,ha,hit⟩))).trans ?_
  exact add_le_add (add_le_add (prEvent_exists_finset_le_card_mul _ _ _ small) le_rfl) le_rfl

end Socket.Credential.TaggedFamily

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedLinkLocal
import Socket.Credential.ExpectedVisits

/-! # From fixed-input simulation to adaptive witness privacy

For each pair i, choose an allowance for the number of visits to
that pair. Error from the true setup-dependent selection above
these allowances is charged explicitly. A second result uses a
stronger local simulation premise but has no selection surcharge
on good public parameters. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Collusion

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Session Session.Visible
variable (d : Description)

open Filter
variable {S : Type} (play : Play d S) (start : Params d → S)

noncomputable def over (w : Query d → ℝ≥0∞) :=
  excess (respond d true) d.protocol.setup play start w

theorem weighted (w : Query d → ℝ≥0∞) (δ : ℝ≥0∞) (priv : d.protocol.Private δ) :
    tv (experiment d play start false) (experiment d play start true) ≤
      (∑' i, w i) * (2*δ) + over d play start w := by
  rw [← ENNReal.tsum_mul_right]
  exact smooth _ _ _ play start w (fun _ => 2*δ) (fun i => single d i δ priv)

theorem covered (w : Query d → ℝ≥0∞) (δ : ℝ≥0∞) (priv : d.protocol.Private δ)
    (control : ∀ a ∈ support d.protocol.setup, ∀ i,
      visits (answer (respond d true) a) (play a) (start a) i ≤ w i) :
    tv (experiment d play start false) (experiment d play start true) ≤
      (∑' i, w i) * (2*δ) :=
  exposure_common _ _ _ play start w (2*δ) control (fun i => single d i δ priv)

namespace Series
variable (f : ℕ → Description) {H : ℕ → Type}
    (adversary : ∀ n, Play (f n) (H n)) (initial : ∀ n, Params (f n) → H n)

noncomputable def distanceAt (n : ℕ) :=
  tv (experiment (f n) (adversary n) (initial n) false)
     (experiment (f n) (adversary n) (initial n) true)

theorem selection (ok : Family.Statistical f)
    (w : ∀ n, Query (f n) → ℝ≥0∞) (M : ℕ → ℕ) (poly : Cslib.PolynomiallyBounded M)
    (mass : ∀ n, (∑' i, w n i) ≤ (M n : ℝ≥0∞))
    (small : negligible fun n => over (f n) (adversary n) (initial n) (w n)) :
    negligible (distanceAt f adversary initial) := by
  obtain ⟨δ,negl,priv⟩ := ok
  refine negligible_of_eventuallyLE ?_ (((negligible_add negl negl).polynomiallyBounded_mul poly).add small)
  refine Eventually.of_forall fun n => ?_
  refine (weighted (f n) (adversary n) (initial n) (w n) _ (priv n)).trans ?_
  rw [two_mul]
  exact add_le_add (mul_le_mul_left (mass n) _) le_rfl

theorem uniform_after_setup (bad : ∀ n, Params (f n) → Prop)
    (rare : negligible fun n => Pr{let h ← (f n).protocol.setup}[bad n h])
    (e : ∀ n, Rates (f n)) (small : negligible fun n => (e n).total)
    (k : ℕ → ℕ) (poly : Cslib.PolynomiallyBounded k)
    (limit : ∀ n, ∀ h ∈ support (f n).protocol.setup,
      ¬ bad n h → (adversary n h).length ≤ k n)
    (good : ∀ n, ∀ h ∈ support (f n).protocol.setup, ¬ bad n h → At (f n) h (e n)) :
    negligible (distanceAt f adversary initial) := by
  refine negligible_of_eventuallyLE ?_ (rare.add ((negligible_add small small).polynomiallyBounded_mul poly))
  refine Eventually.of_forall fun n => ?_
  refine (except_bad (f n) (e n) (adversary n) (initial n) (bad n) (k n)
    (limit n) (good n)).trans ?_
  rw [two_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right' (prEvent_le_one _))

end Series

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Collusion

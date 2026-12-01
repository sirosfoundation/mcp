-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Pseudonym.Prover
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.SetTheory.Cardinal.Finite

/-!
First-message predictability for ideal uniform masks. Varying one field scalar in the
blinding coordinates sends any fixed fiber into `|F|` disjoint mask sets. The same bound
applies after the simulator shifts the representation by the fixed challenge term.
-/

open OracleComp OracleSpec ENNReal
open Socket Star

namespace Pseudonym

variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {k : ℕ}

variable [SampleableType (Openings F k)]

/-- A fixed first message has mass at most `1 / |F|` under ideal uniform masks. -/
theorem uniform_firstMessage_le (pg : PedGens G) (s : Statement F G k)
    (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) (t : First G k) :
    Pr{let a ← $ᵗ (Openings F k)}[representation pg s a = t] ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let d : Openings F k := fun _ => (0, 1)
  have hd : representation pg s d ≠ 0 := by
    intro eq
    have h := congrArg (fun x : First G k => x.1 ⟨0, hk⟩) eq
    exact hY1 (by simpa [representation, d] using h)
  exact uniform_linear_fiber_le (representation pg s) d hd t

/-- The socket's honest commitment predictability premise with `β = 1 / |F|`. -/
theorem entry_predictable (pg : PedGens G) (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) :
    CommitPredictable (entry (F := F) (k := k) pg) (Fintype.card F : ℝ≥0∞)⁻¹ := by
  intro s w t _
  change Pr{let x ← (do
    let a ← $ᵗ (Openings F k)
    pure (representation pg s a, a))}[x.1 = t] ≤ _
  simpa only [bind_pure_comp, Functor.map_map, Function.comp_def] using uniform_firstMessage_le pg s hk hY1 t

private theorem shifted_firstMessage_le (pg : PedGens G) (s : Statement F G k)
    (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) (b t : First G k) :
    Pr{let a ← $ᵗ (Openings F k)}[representation pg s a - b = t] ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  simpa only [sub_eq_iff_eq_add] using uniform_firstMessage_le pg s hk hY1 (t + b)

/-- The simulator obeys the same bound at every fixed challenge. -/
theorem simulateFixed_predictable (pg : PedGens G) (s : Statement F G k)
    (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) (c : F) (t : First G k) :
    Pr{let r ← simulateFixed pg s c}[r.1 = t] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  unfold simulateFixed
  simp only [bind_pure_comp, Functor.map_map]
  exact shifted_firstMessage_le pg s hk hY1 (c • s.target) t

/-- The socket's full simulated-transcript predictability premise with `β = 1 / |F|`. -/
theorem simulateTranscript_predictable [SampleableType F] (pg : PedGens G) (s : Statement F G k)
    (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) (t : First G k) :
    Pr{let r ← simulateTranscript (F := F) pg s}[(r.map Prod.fst) = some t] ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  unfold simulateTranscript
  refine prEvent_bind_le_of_forall_le _ _ _ fun c => ?_
  simp only [bind_pure_comp, Functor.map_map]
  classical
  refine le_trans (prEvent_mono _ _ (fun z => representation pg s z - c • s.target = t) fun z h => ?_)
    (shifted_firstMessage_le pg s hk hY1 (c • s.target) t)
  by_cases hn : ((fs pg).firstMsg s (c, z)).2 = 0
  · simp [keepMask, hn] at h
  · change (fs pg).firstMsg s (c, z) = t
    simpa [keepMask, hn] using h

end Pseudonym

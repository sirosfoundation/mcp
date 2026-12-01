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

/-- The mask fiber injects into the full mask domain after adjoining one field scalar. -/
private theorem firstMessage_card_mul_le (pg : PedGens G) (s : Statement G k)
    (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) (t : First G k) :
    Nat.card {a : Openings F k // representation pg s a = t} * Fintype.card F ≤
      Fintype.card (Openings F k) := by
  let d : Openings F k := fun _ => (0, 1)
  have hd : representation pg s d ≠ 0 := by
    intro eq
    have h := congrArg (fun x : First G k => x.1 ⟨0, hk⟩) eq
    exact hY1 (by simpa [representation, d] using h)
  let Fiber := {a : Openings F k // representation pg s a = t}
  let shift : Fiber × F → Openings F k := fun p => responseShift p.2 d p.1.val
  have hinj : Function.Injective shift := by
    rintro ⟨a, x⟩ ⟨b, y⟩ e
    change responseShift x d a.val = responseShift y d b.val at e
    have himage := congrArg (representation pg s) e
    have image_shift (m : Fiber) (r : F) :
        representation pg s (responseShift r d m.val) = t + r • representation pg s d := by
      change representation pg s (Add.add m.val (r • d)) = _
      calc
        _ = representation pg s m.val + representation pg s (r • d) :=
          map_add (representation pg s) m.val (r • d)
        _ = _ := by rw [m.property, map_smul]
    simp only [image_shift] at himage
    have hxy := smul_left_injective F hd (add_left_cancel himage)
    subst y
    exact Prod.ext (Subtype.ext ((responseShift x d).injective e)) rfl
  have hc := Nat.card_le_card_of_injective shift hinj
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card (α := F),
    Nat.card_eq_fintype_card (α := Openings F k), Fiber] using hc


variable [SampleableType (Openings F k)]

/-- A fixed first message has mass at most `1 / |F|` under ideal uniform masks. -/
theorem uniform_firstMessage_le (pg : PedGens G) (s : Statement G k)
    (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) (t : First G k) :
    Pr{let a ← $ᵗ (Openings F k)}[representation pg s a = t] ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  let event : Openings F k → Prop := fun a => representation pg s a = t
  have hcount : (Finset.univ.filter event).card * Fintype.card F ≤
      Fintype.card (Openings F k) := by
    rw [← Nat.subtype_card (p := event) (Finset.univ.filter event) (by simp)]
    exact firstMessage_card_mul_le pg s hk hY1 t
  have hcast : ((Finset.univ.filter event).card : ℝ≥0∞) * Fintype.card F ≤
      Fintype.card (Openings F k) := by exact_mod_cast hcount
  have hq : (Fintype.card F : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  change Pr{let a ← $ᵗ (Openings F k)}[event a] ≤ _
  rw [SampleableType.prEvent_uniformSample]
  apply ENNReal.div_le_of_le_mul
  calc
    ((Finset.univ.filter event).card : ℝ≥0∞) =
        (((Finset.univ.filter event).card : ℝ≥0∞) * Fintype.card F) *
          (Fintype.card F : ℝ≥0∞)⁻¹ := (ENNReal.mul_inv_cancel_right hq (by simp)).symm
    _ ≤ (Fintype.card (Openings F k) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ :=
      mul_le_mul' hcast le_rfl
    _ = (Fintype.card F : ℝ≥0∞)⁻¹ * Fintype.card (Openings F k) := mul_comm _ _

/-- The socket's honest commitment predictability premise with `β = 1 / |F|`. -/
theorem entry_predictable (pg : PedGens G) (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) :
    CommitPredictable (entry (F := F) (k := k) pg) (Fintype.card F : ℝ≥0∞)⁻¹ := by
  intro s w t _
  change Pr{let x ← (do
    let a ← $ᵗ (Openings F k)
    pure (representation pg s a, a))}[x.1 = t] ≤ _
  simpa only [bind_pure_comp, Functor.map_map, Function.comp_def] using uniform_firstMessage_le pg s hk hY1 t

private theorem shifted_firstMessage_le (pg : PedGens G) (s : Statement G k)
    (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) (b t : First G k) :
    Pr{let a ← $ᵗ (Openings F k)}[representation pg s a - b = t] ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  simpa only [sub_eq_iff_eq_add] using uniform_firstMessage_le pg s hk hY1 (t + b)

/-- The simulator obeys the same bound at every fixed challenge. -/
theorem simulateFixed_predictable (pg : PedGens G) (s : Statement G k)
    (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) (c : F) (t : First G k) :
    Pr{let r ← simulateFixed pg s c}[r.1 = t] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  unfold simulateFixed
  simp only [bind_pure_comp, Functor.map_map]
  exact shifted_firstMessage_le pg s hk hY1 (c • s.target) t

/-- The socket's full simulated-transcript predictability premise with `β = 1 / |F|`. -/
theorem simulateTranscript_predictable [SampleableType F] (pg : PedGens G) (s : Statement G k)
    (hk : 0 < k) (hY1 : pg.Y1 ≠ 0) (t : First G k) :
    Pr{let r ← simulateTranscript (F := F) pg s}[(r.map Prod.fst) = some t] ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  unfold simulateTranscript
  refine prEvent_bind_le_of_forall_le _ _ _ fun c => ?_
  simp only [bind_pure_comp, Functor.map_map]
  simp only [Option.map_some, Option.some.injEq]
  exact shifted_firstMessage_le pg s hk hY1 (c • s.target) t

end Pseudonym

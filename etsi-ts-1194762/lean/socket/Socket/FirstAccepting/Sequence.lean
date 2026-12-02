-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table.Until
import Star.Table.Success

/-! # Failure probability across the first-accepting rounds -/

open OracleComp OracleSpec ENNReal Rewinding

namespace Socket.FirstAccepting
open Star

/-- A missing round or an incompatible retained reply spoils the sequence.
The bound counts each round once and allows any counter inherited from earlier rounds. -/
theorem sequenceFailure_le {Q α β : Type} (T : Q → α) : ∀ {m : ℕ}
    (rounds : Fin m → OracleComp (unifSpec + rerunSpec Q α) (Option β))
    (ok : Fin m → β → Prop) (loss : Fin m → ℝ≥0∞),
    (∀ i s, Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (rounds i)).run s}[
      ¬ ∃ x, z.1 = some x ∧ ok i x] ≤ loss i) →
    ∀ s, Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (untilFail rounds)).run s}[
      ¬ ∃ rs, z.1 = some rs ∧ ∀ i, ok i (rs i)] ≤ ∑ i, loss i
  | 0, _, _, _, _, _ => by
      simp [untilFail, prEvent_pure_prop]
      funext i
      exact i.elim0
  | m + 1, rounds, ok, loss, hr, s => by
      classical
      rw [run_untilFail_succ, Fin.sum_univ_succ]
      refine (prEvent_bind_le_prEvent_add_of_support _ _
        (fun z => ¬ ∃ x, z.1 = some x ∧ ok 0 x) _
        (ε := ∑ i : Fin m, loss i.succ) ?_).trans (add_le_add (hr 0 s) le_rfl)
      rintro ⟨o, k⟩ _ hh
      obtain ⟨x, hx, hgood⟩ := Classical.not_not.mp hh
      change o = some x at hx
      subst o
      simp only [Functor.map_map]
      refine (prEvent_mono _ _ _ ?_).trans
        (sequenceFailure_le T (fun i : Fin m => rounds i.succ)
          (fun i => ok i.succ) (fun i => loss i.succ) (fun i => hr i.succ) k)
      intro z h ⟨ys, hys, hy⟩
      apply h
      refine ⟨Fin.cons x ys, by simp [hys], ?_⟩
      exact Fin.cases (by simpa using hgood) (fun i => by simpa using hy i)

end Socket.FirstAccepting

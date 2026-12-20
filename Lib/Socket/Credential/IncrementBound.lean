-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PluginProjection

/-! # Extending a complete public view

The left input may retain private data, including all of the commitments'
opening coins. Only the visible part is supplied to the public simulator. -/

namespace Socket.Credential.Session.Increment
open OracleComp OracleSpec ENNReal MeasureTheory

variable {T X Y : Type}
    (p : ProbComp T) (visible : T → X) (real : T → ProbComp Y)
    (add : X → ProbComp Y) (δ : ℝ≥0∞)
    (localBound : ∀ t ∈ support p, tv (real t) (add (visible t)) ≤ δ)

include localBound

theorem extend (q : ProbComp X) (ε : ℝ≥0∞)
    (old : tv (visible <$> p) q ≤ ε) :
    tv (p >>= real) (q >>= add) ≤ ε + δ := by
  have cmp : tv (visible <$> p) (id <$> q) ≤ ε := by simpa using old
  refine (projected_bind p q visible id real add (fun _ => δ) ?_).trans
    (add_le_add cmp (average_le _ _ (fun _ _ => le_rfl)))
  intro t ht x _ e
  change visible t = x at e
  rw [← e]
  exact localBound t ht

theorem hybrid :
    tv (p >>= real) ((visible <$> p) >>= add) ≤ δ := by
  have h : tv (visible <$> p) (visible <$> p) ≤ 0 := by
    let : MeasurableSpace X := ⊤
    exact (measureETVDist_self _).le
  simpa using (extend p visible real add δ localBound _ 0 h)

end Socket.Credential.Session.Increment

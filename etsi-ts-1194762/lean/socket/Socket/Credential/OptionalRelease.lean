-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Erasure

/-! # Optional, data-dependent suppression of a public output

Each side may have its own coins, hidden input and release rule.
The unsuppressed outputs need only agree in distribution. A release
can depend on every draw, including state used by an earlier call.
Any baseline abort remains an abort and costs nothing extra. -/

namespace Socket.Credential.Session

open OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {A T U : Type} (p : ProbComp T) (raw out : T → Option A)

theorem onlyRemoves (h : ∀ t ∈ support p, out t = none ∨ out t = raw t) :
    ∀ B : Option A → Prop, ¬ B none →
      Pr{let x ← out <$> p}[B x] ≤ Pr{let x ← raw <$> p}[B x] := by
  intro B no
  rw [prEvent_map,prEvent_map]
  apply prEvent_mono_of_support
  intro t ht b
  rcases h t ht with e | e
  · exact (no (e ▸ b)).elim
  · exact e ▸ b

theorem extraStop :
    Pr{let x ← out <$> p}[x = none] ≤
      Pr{let x ← raw <$> p}[x = none] + Pr{let t ← p}[out t ≠ raw t] := by
  rw [prEvent_map,prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans (prEvent_or_le _ _ _)
  intro t stopped
  by_cases eq : out t = raw t
  · exact Or.inl (eq ▸ stopped)
  · exact Or.inr eq

variable (q : ProbComp U) (other shown : U → Option A)
    (same : raw <$> p =ᵈ other <$> q)
    (left : ∀ t ∈ support p, out t = none ∨ out t = raw t)
    (right : ∀ u ∈ support q, shown u = none ∨ shown u = other u)

include same left right

theorem optionalRelease (ε : ℝ≥0∞)
    (x : Pr{let t ← p}[out t ≠ raw t] ≤ ε)
    (y : Pr{let u ← q}[shown u ≠ other u] ≤ ε) :
    tv (out <$> p) (shown <$> q) ≤ ε := by
  refine erasure_max _ _ (raw <$> p) ε (onlyRemoves p raw out left) ?_ ?_ ?_
  · intro B no
    rw [same.prEvent_eq B]
    exact onlyRemoves q other shown right B no
  · exact (extraStop p raw out).trans (add_le_add le_rfl x)
  · rw [same.prEvent_eq (· = none)]
    exact (extraStop q other shown).trans (add_le_add le_rfl y)

theorem optionalMaximum :
    tv (out <$> p) (shown <$> q) ≤
      max (Pr{let t ← p}[out t ≠ raw t]) (Pr{let u ← q}[shown u ≠ other u]) :=
  optionalRelease p raw out q other shown same left right _
    (le_max_left _ _) (le_max_right _ _)

end Socket.Credential.Session

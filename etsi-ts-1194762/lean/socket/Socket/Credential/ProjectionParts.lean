-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import Socket.Credential.OptionalTransfer

/-! # Rules for projecting an optional observation without conditioning -/

namespace Socket.Credential.Session.Replacement

open OracleComp OracleSpec ENNReal MeasureTheory
set_option maxHeartbeats 1500000

variable {A B Z : Type} (cut : A → Option B)

theorem splitDraw (p : ProbComp Z) (f : Z → ProbComp A) (g : Z → ProbComp B)
    (step : ∀ z, part cut (f z) (g z)) : part cut (p >>= f) (p >>= g) := by
  let : MeasurableSpace Z := ⊤
  intro t
  rw [prEvent_bind_eq_lintegral_of_discrete,prEvent_bind_eq_lintegral_of_discrete]
  exact lintegral_mono fun z => step z t

theorem ignoreDraw (p : ProbComp Z) (f : Z → ProbComp A) (g : ProbComp B)
    (step : ∀ z, part cut (f z) g) : part cut (p >>= f) g := by
  intro t
  have H := splitDraw cut p f (fun _ => g) step t
  let : MeasurableSpace Z := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete] at H
  rw [prEvent_bind_eq_lintegral_of_discrete,lintegral_const] at H
  rw [prEvent_bind_eq_lintegral_of_discrete]
  simpa using H

theorem erase (a : A) (g : ProbComp B) (silent : cut a = none) :
    part cut (pure a) g := by
  intro t
  simp [silent]

theorem report (a : A) (b : B) (honest : cut a = none ∨ cut a = some b) :
    part cut (pure a) (pure b) := by
  rcases honest with h|h
  · exact erase cut a _ h
  · intro t
    simp [h]

theorem replaceSource (p q : ProbComp A) (r : ProbComp B)
    (same : p =ᵈ q) (h : part cut q r) : part cut p r := by
  intro t
  let : MeasurableSpace A := ⊤
  rw [prEvent_eq_evalDist_of_discrete,same.evalDist_eq,← prEvent_eq_evalDist_of_discrete]
  exact h t

end Socket.Credential.Session.Replacement

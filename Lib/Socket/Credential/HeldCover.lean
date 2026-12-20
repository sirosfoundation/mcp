-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.HeldReport

/-! # Finite prior covers for whole-report sessions

The support of a live cache is finite after every bounded round from a
finitely occupied initial table. Filtering that support can be done
before the next presentation. This is a cost definition only.
-/

namespace Socket.Credential.Session.Held
open OracleComp OracleSpec

variable {H R Q S Y : Type}

noncomputable def occupied (t : Cache H R) : Finset H := by
  classical
  exact if h : {x | (t x).isSome}.Finite then h.toFinset else ∅

theorem mem_occupied {t : Cache H R} {n : ℕ} (size : CacheSize t n) (x : H) :
    x ∈ occupied t ↔ (t x).isSome := by
  classical
  obtain ⟨l,_,all⟩ := size
  have hf : {j | (t j).isSome}.Finite := l.finite_toSet.subset fun j hj => all j hj
  rw [occupied,dite_eq_left hf,Set.Finite.mem_toFinset]
  rfl

variable [DecidableEq H] [SampleableType R]

theorem finite_path (call : Kernel Q (Cache H R) Y)
    (eligible : Q → Cache H R → Prop) (g : ℕ)
    (cover : ∀ i t n, CacheSize t n → eligible i t)
    (growth : ∀ i t n, CacheSize t n → ∀ z ∈ support (call i t), CacheSize z.2 (n+g))
    (steps : List (Round S H R Q Y)) (s : S) (t : Cache H R)
    (n : ℕ) (size : CacheSize t n) :
    OnPath call eligible (steps.map Round.step) s t := by
  induction steps generalizing s t n with
  | nil => trivial
  | cons a steps ih =>
    intro q hq
    have h := (observer_effect a s t hq).2 n size
    exact ⟨cover _ _ _ h,fun z hz => ih _ _ _ (growth _ _ _ h z hz)⟩

end Socket.Credential.Session.Held

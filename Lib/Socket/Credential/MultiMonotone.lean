-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiExposure

namespace Socket.Credential.MultiUser.Tree
open OracleComp OracleSpec ENNReal
variable {n : ℕ} {M R Q Y A : Type} {a : Roster n M}
variable (sign : M → ProbComp (Option R)) (present : M → Option R → Q → ProbComp Y)
    (mock : M → Q → ProbComp Y) (price : M → Q → ℝ≥0∞) (post : A → Prop)

theorem more (p : Tree n M R Q Y A a) {d e : ℝ≥0∞}
    (h : safe sign present mock price post p d) (he : d ≤ e) :
    safe sign present mock price post p e := by
  induction p with
  | done => exact h
  | toss _ _ ih | issue _ _ ih | reveal _ _ _ _ _ ih =>
    rw [safe] at h ⊢
    exact fun x hx => ih x (h x hx)
  | enroll _ _ _ _ _ ih jh =>
    rw [safe] at h ⊢
    exact ⟨ih h.1,jh h.2⟩
  | «show» =>
    rw [safe] at h ⊢
    obtain ⟨b,hb,h⟩ := h
    exact ⟨b,hb.trans he,h⟩

end Socket.Credential.MultiUser.Tree

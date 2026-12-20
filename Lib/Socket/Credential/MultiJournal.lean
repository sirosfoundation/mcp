-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiProgram
import Socket.Credential.MultiPending
import Socket.Credential.ServiceAttribution

/-! Authentic histories. Every direct success and promoted credential
has an actual successful draw. The pending entries are tied to the
particular enrollment row, including when two messages agree. -/
namespace Socket.Credential.MultiUser
open OracleComp OracleSpec ENNReal
variable {n : ℕ} {M R Q Y A : Type} {a : Roster n M}
variable (sign : M → ProbComp (Option R))

inductive Proven : Journal n M R → Prop where
  | start : Proven []
  | direct {j m r} (h : Proven j) (ok : r ∈ support (sign m)) : Proven (.direct m r :: j)
  | reserve {j i m r} (h : Proven j) (ok : r ∈ support (sign m)) : Proven (.reserve i m r :: j)
  | release {j i m r} (h : Proven j) (prev : Entry.reserve i m (some r) ∈ j) :
      Proven (.release i m r :: j)

structure Authentic (a : Roster n M) (v : Vault n R) (j : Journal n M R) : Prop where
  actual : Proven sign j
  held : ∀ i m, a i = some m → ∃ r, v i = some r ∧ Entry.reserve i m (some r) ∈ j

theorem Proven.draw {j : Journal n M R} (h : Proven sign j) {i m r}
    (mem : Entry.reserve i m r ∈ j) : r ∈ support (sign m) := by
  induction h with
  | start => simp at mem
  | direct _ _ ih | release _ _ ih =>
    exact ih (by simpa using mem)
  | reserve _ ok ih =>
    rcases List.mem_cons.mp mem with e|e
    · cases e; exact ok
    · exact ih e

theorem Proven.issued {j : Journal n M R} (h : Proven sign j) (m : M)
    (mem : m ∈ entitled j) : ∃ r, some r ∈ support (sign m) := by
  induction h with
  | start => simp [entitled] at mem
  | @direct j p r _ ok ih =>
    cases r with
    | none => exact ih mem
    | some x =>
      rcases List.mem_cons.mp mem with e | e
      · exact ⟨x,e.symm ▸ ok⟩
      · exact ih e
  | reserve _ _ ih => exact ih mem
  | @release j i p r h prev ih =>
    rcases List.mem_cons.mp mem with e|e
    · subst p; exact ⟨r,h.draw sign prev⟩
    · exact ih e

theorem Authentic.hold {v : Vault n R} {j : Journal n M R} (h : Authentic sign a v j)
    (i : Fin n) (m : M) (act : a i = some m) : v i ∈ support (sign m) ∧ v i ≠ none := by
  obtain ⟨x,hx,mem⟩ := h.held i m act
  rw [hx]
  exact ⟨h.actual.draw sign mem,by simp⟩

theorem Authentic.put {v : Vault n R} {j : Journal n M R} (h : Authentic sign a v j)
    (i : Fin n) (m : M) (r : R) (ok : some r ∈ support (sign m)) :
    Authentic sign (Function.update a i (some m)) (Function.update v i (some r))
      (.reserve i m (some r) :: j) := by
  refine ⟨.reserve h.actual ok,?_⟩
  intro b w sel
  by_cases e : b = i
  · subst b; rw [Function.update_self] at sel
    cases sel
    exact ⟨r,Function.update_self _ _ _, List.mem_cons_self⟩
  · rw [Function.update_of_ne e] at sel ⊢
    obtain ⟨x,hx,mem⟩ := h.held b w sel
    exact ⟨x,hx,List.mem_cons_of_mem _ mem⟩

theorem Authentic.drop {v : Vault n R} {j : Journal n M R} (h : Authentic sign a v j)
    (i : Fin n) (m : M) (act : a i = some m) :
    ∃ r, v i = some r ∧ Authentic sign (Function.update a i none) (Function.update v i none)
      (.release i m r :: j) := by
  obtain ⟨r,hr,mem⟩ := h.held i m act
  refine ⟨r,hr, .release h.actual mem,?_⟩
  intro b w sel
  by_cases e : b = i
  · subst b; simp at sel
  · rw [Function.update_of_ne e] at sel ⊢
    obtain ⟨x,hx,mx⟩ := h.held b w sel
    exact ⟨x,hx,List.mem_cons_of_mem _ mx⟩

theorem Authentic.prepend {v : Vault n R} {j : Journal n M R} (h : Authentic sign a v j)
    (e : Entry n M R) (ok : Proven sign (e :: j)) : Authentic sign a v (e :: j) := by
  refine ⟨ok,fun i m h₁ => ?_⟩
  obtain ⟨x,hx,mem⟩ := h.held i m h₁
  exact ⟨x,hx,List.mem_cons_of_mem _ mem⟩

end Socket.Credential.MultiUser

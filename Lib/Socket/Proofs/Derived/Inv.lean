-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.Defs

/-!
# P1.33 The derived-challenge bridge: the invariant of the coupled worlds

`BInv` holds initially and is kept by the steps of `hA` off `bad`: a derivation query (`see`,
`deriv`), a cached root query (`rec₁` of the recorded tuple changes nothing), and a fresh root
query whose root is new (`fresh`).
-/

namespace Socket.Derived

variable {H Root I SubI : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]

omit [DecidableEq H] [DecidableEq I] in
theorem mem_addSeen_self (r : Root) (l : List Root) : r ∈ addSeen r l := by
  unfold addSeen; split_ifs with h <;> simp [h]

omit [DecidableEq H] [DecidableEq I] in
theorem mem_addSeen_of_mem {x : Root} (r : Root) {l : List Root} (h : x ∈ l) :
    x ∈ addSeen r l := by
  unfold addSeen; split_ifs <;> simp [h]

omit [DecidableEq H] [DecidableEq Root] [DecidableEq I] in
theorem binv_init : BInv (BState.init : BState H Root I SubI) where
  c₁_T _ := rfl
  T_s₁ _ _ _ h := by cases h
  T_c₂ _ _ _ _ h := by cases h
  s₁_T _ _ h := by cases h
  s₂_c₂ _ _ _ := rfl
  c₂_seen _ _ h := by cases h
  T_seen _ _ _ h := by cases h
  T_inj _ _ _ _ _ h := by cases h

variable {s : BState H Root I SubI}

omit [DecidableEq H] [DecidableEq I] in
theorem binv_see (hI : BInv s) (r : Root) : BInv (s.see r) where
  c₁_T := hI.c₁_T
  T_s₁ := hI.T_s₁
  T_c₂ := hI.T_c₂
  s₁_T := hI.s₁_T
  s₂_c₂ := hI.s₂_c₂
  c₂_seen r' i h := mem_addSeen_of_mem r (hI.c₂_seen r' i h)
  T_seen h r' d hT := mem_addSeen_of_mem r (hI.T_seen h r' d hT)
  T_inj := hI.T_inj

omit [DecidableEq H] [DecidableEq I] in
theorem rec₁_self {r : Root} {d : I → SubI} (h : s.s₁ r = some d) : s.rec₁ r d = s := by
  cases s
  simp only [BState.rec₁, BState.mk.injEq, true_and, and_true]
  rw [← h, Function.update_eq_self]

omit [DecidableEq H] in
theorem binv_deriv (hI : BInv s) {r : Root} {i : I} (hc : s.c₂ (r, i) = none) (v : SubI) :
    BInv (s.deriv r i v
      (if s.s₁ r = none then Function.update s.s₂ (r, i) (some v) else s.s₂)) where
  c₁_T := hI.c₁_T
  T_s₁ := hI.T_s₁
  T_c₂ h r' d i' hT := by
    have hne : (r', i') ≠ (r, i) := by
      rintro ⟨⟩
      rw [hI.T_c₂ h _ d _ hT] at hc
      cases hc
    simp only [BState.deriv, Function.update_of_ne hne]
    exact hI.T_c₂ h r' d i' hT
  s₁_T := hI.s₁_T
  s₂_c₂ r' i' hs := by
    simp only [BState.deriv] at hs ⊢
    by_cases e : (r', i') = (r, i)
    · cases e; simp [hs]
    · rw [Function.update_of_ne e, hI.s₂_c₂ r' i' hs]
      split_ifs <;> simp [Function.update_of_ne e]
  c₂_seen r' i' h := by
    simp only [BState.deriv] at h ⊢
    by_cases e : (r', i') = (r, i)
    · cases e; exact mem_addSeen_self r _
    · rw [Function.update_of_ne e] at h
      exact mem_addSeen_of_mem r (hI.c₂_seen r' i' h)
  T_seen h r' d hT := mem_addSeen_of_mem r (hI.T_seen h r' d hT)
  T_inj := hI.T_inj

omit [DecidableEq I] in
theorem binv_fresh (hI : BInv s) {h : H} (hT : s.T h = none) {r : Root} (hr : r ∉ s.seen)
    (d : I → SubI) : BInv (s.fresh h r d) where
  c₁_T h' := by
    simp only [BState.fresh]
    by_cases e : h' = h
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e, hI.c₁_T]
  T_s₁ h' r' d' hT' := by
    simp only [BState.fresh] at hT' ⊢
    by_cases e : h' = h
    · subst e; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hT'
      obtain ⟨rfl, rfl⟩ := hT'; simp
    · rw [Function.update_of_ne e] at hT'
      have hne : r' ≠ r := fun e' => hr (e' ▸ hI.T_seen h' r' d' hT')
      rw [Function.update_of_ne hne, hI.T_s₁ h' r' d' hT']
  T_c₂ h' r' d' i hT' := by
    simp only [BState.fresh, fill] at hT' ⊢
    by_cases e : h' = h
    · subst e; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hT'
      obtain ⟨rfl, rfl⟩ := hT'
      have hc : s.c₂ (r, i) = none := by
        cases hc : s.c₂ (r, i) with
        | none => rfl
        | some v => exact absurd (hI.c₂_seen r i (by simp [hc])) hr
      simp [hc]
    · rw [Function.update_of_ne e] at hT'
      simp [hI.T_c₂ h' r' d' i hT']
  s₁_T r' d' hs := by
    simp only [BState.fresh] at hs ⊢
    by_cases e : r' = r
    · subst e; simp only [Function.update_self, Option.some.injEq] at hs
      exact ⟨h, by simp [hs]⟩
    · rw [Function.update_of_ne e] at hs
      obtain ⟨h'', hh⟩ := hI.s₁_T r' d' hs
      have hne : h'' ≠ h := fun e' => by rw [e', hT] at hh; cases hh
      exact ⟨h'', by rw [Function.update_of_ne hne, hh]⟩
  s₂_c₂ r' i hs := by
    simp only [BState.fresh, fill] at hs ⊢
    have hne : r' ≠ r := fun e => by subst e; simp at hs
    rw [Function.update_of_ne hne] at hs
    rw [← hI.s₂_c₂ r' i hs]
    cases s.c₂ (r', i) <;> simp [hne]
  c₂_seen r' i hc := by
    simp only [BState.fresh, fill, List.mem_cons] at hc ⊢
    cases hc' : s.c₂ (r', i) with
    | some v => exact Or.inr (hI.c₂_seen r' i (by simp [hc']))
    | none =>
      rw [hc'] at hc
      by_cases e : r' = r
      · exact Or.inl e
      · simp [e] at hc
  T_seen h' r' d' hT' := by
    simp only [BState.fresh, List.mem_cons] at hT' ⊢
    by_cases e : h' = h
    · subst e; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hT'
      exact Or.inl hT'.1.symm
    · rw [Function.update_of_ne e] at hT'
      exact Or.inr (hI.T_seen h' r' d' hT')
  T_inj h₁ h₂ r' d₁ d₂ h1 h2 := by
    simp only [BState.fresh] at h1 h2
    by_cases e1 : h₁ = h <;> by_cases e2 : h₂ = h
    · rw [e1, e2]
    · subst e1; rw [Function.update_of_ne e2] at h2
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h1
      exact absurd (h1.1 ▸ hI.T_seen h₂ r' d₂ h2) hr
    · subst e2; rw [Function.update_of_ne e1] at h1
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h2
      exact absurd (h2.1 ▸ hI.T_seen h₁ r' d₁ h1) hr
    · rw [Function.update_of_ne e1] at h1; rw [Function.update_of_ne e2] at h2
      exact hI.T_inj h₁ h₂ r' d₁ d₂ h1 h2

end Socket.Derived

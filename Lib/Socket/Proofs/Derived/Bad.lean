-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.Agree

/-!
# P1.37 The derived-challenge bridge: the bad event of the prover

`bad` is set when a fresh root is a root returned before or used in a derivation query before.
* `hA_absorb`, `hB_absorb`: `bad` stays set;
* `prEvent_mem_le`: a uniform root lies in a list of `L` roots with probability at most `L/|Root|`;
* **`badP`**: a computation with at most `qr` root queries and `qd` derivation queries, from a
  state with `L` seen roots and `bad` unset, sets `bad` with probability at most
  `qr·(L + qr + qd)/|Root|` (each fresh root is uniform; the seen roots grow by at most one per
  query);
* `seenP`: it adds at most `qr + qd` seen roots; `binvP`: it keeps `BInv` off `bad`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Derived

variable {H Root I SubI : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]
  [SampleableType Root] [SampleableType SubI] [Fintype I]

theorem hA_absorb (t : (TwoSpec H Root I SubI).Domain) (s : BState H Root I SubI)
    (hb : s.bad = true) : ∀ z ∈ support ((hA t).run s), z.2.bad = true := by
  intro z hz
  rcases t with (n | h) | ⟨r, i⟩
  · simp only [hA, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨a, -, rfl⟩ := hz; exact hb
  · cases hc : s.c₁ h with
    | some r =>
      simp only [hA, StateT.run_mk, hc, support_pure, Set.mem_singleton_iff] at hz
      subst hz; cases s.T h <;> exact hb
    | none =>
      simp only [hA, StateT.run_mk, hc, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨r, -, d, -, rfl⟩ := hz
      simp [BState.fresh, hb]
  · cases hc : s.c₂ (r, i) with
    | some v =>
      simp only [hA, StateT.run_mk, hc, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hb
    | none =>
      simp only [hA, StateT.run_mk, hc, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨v, -, rfl⟩ := hz; exact hb

theorem hB_absorb (t : (TwoSpec H Root I SubI).Domain) (s : BState H Root I SubI)
    (hb : s.bad = true) : ∀ z ∈ support ((hB t).run s), z.2.bad = true := by
  intro z hz
  rcases t with (n | h) | ⟨r, i⟩
  · simp only [hB, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨a, -, rfl⟩ := hz; exact hb
  · cases hc : s.T h with
    | some rd =>
      simp only [hB, StateT.run_mk, hc, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hb
    | none =>
      simp only [hB, StateT.run_mk, hc, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨rd, -, rfl⟩ := hz
      simp [BState.fresh, hb]
  · cases hs : s.s₁ r with
    | some d =>
      simp only [hB, StateT.run_mk, hs, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hb
    | none =>
      cases hv : s.s₂ (r, i) with
      | some v =>
        simp only [hB, StateT.run_mk, hs, hv, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hb
      | none =>
        simp only [hB, StateT.run_mk, hs, hv, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hz
        obtain ⟨v, -, rfl⟩ := hz; exact hb

omit [DecidableEq H] [DecidableEq I] [SampleableType SubI] [Fintype I] in
theorem prEvent_mem_le [Fintype Root] (l : List Root) :
    Pr{let r ← $ᵗ Root}[r ∈ l] ≤ (l.length : ℝ≥0∞) / Fintype.card Root := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right ?_ _
  norm_cast
  refine (Finset.card_le_card fun r hr => ?_).trans (List.toFinset_card_le l)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact List.mem_toFinset.mpr hr

omit [DecidableEq H] [DecidableEq I] [SampleableType Root] [SampleableType SubI] [Fintype I] in
theorem length_addSeen_le (r : Root) (l : List Root) : (addSeen r l).length ≤ l.length + 1 := by
  unfold addSeen; split_ifs <;> simp

theorem step_coin (n : ℕ) (s : BState H Root I SubI) :
    ∀ z ∈ support ((hA (.inl (.inl n))).run s), z.2 = s := by
  intro z hz
  simp only [hA, StateT.run_lift, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨a, -, rfl⟩ := hz; rfl

theorem step_root_seen (h : H) (s : BState H Root I SubI) :
    ∀ z ∈ support ((hA (.inl (.inr h))).run s), z.2.seen.length ≤ s.seen.length + 1 := by
  intro z hz
  cases hc : s.c₁ h with
  | some r =>
    simp only [hA, StateT.run_mk, hc, support_pure, Set.mem_singleton_iff] at hz
    subst hz; cases s.T h <;> simp [BState.rec₁]
  | none =>
    simp only [hA, StateT.run_mk, hc, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨r, -, d, -, rfl⟩ := hz
    simp [BState.fresh]

theorem step_root_bad [Fintype Root] (h : H) (s : BState H Root I SubI) (hb : s.bad = false) :
    Pr{let z ← (hA (.inl (.inr h))).run s}[z.2.bad = true] ≤
      (s.seen.length : ℝ≥0∞) / Fintype.card Root := by
  cases hc : s.c₁ h with
  | some r =>
    simp only [hA, StateT.run_mk, hc]
    cases s.T h <;> simp [BState.rec₁, hb]
  | none =>
    simp only [hA, StateT.run_mk, hc]
    refine (prEvent_bind_le_prEvent_mul_of_forall_le _ _ (· ∈ s.seen) _ (ε := 1)
      (fun _ _ => prEvent_le_one _) fun r hr => ?_).trans ?_
    · simp [BState.fresh, hb, hr]
    · rw [mul_one]; exact prEvent_mem_le s.seen

theorem step_deriv (r : Root) (i : I) (s : BState H Root I SubI) :
    ∀ z ∈ support ((hA (.inr (r, i))).run s),
      z.2.bad = s.bad ∧ z.2.seen = addSeen r s.seen := by
  intro z hz
  cases hc : s.c₂ (r, i) with
  | some v =>
    simp only [hA, StateT.run_mk, hc, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact ⟨rfl, rfl⟩
  | none =>
    simp only [hA, StateT.run_mk, hc, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨v, -, rfl⟩ := hz; exact ⟨rfl, rfl⟩

end Socket.Derived

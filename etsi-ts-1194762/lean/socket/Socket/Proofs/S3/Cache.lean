-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S3.Seq

/-!
# P2.2 (S3) Cache growth of the lazily sampled oracle

* `roImpl_mono`: answered points stay answered;
* `roImpl_size`: a computation with at most `q` oracle queries adds at most `q` points;
* `prefGood_of_final`: if every final state of a sequence's run has at most `N` answered points,
  so does every state its prefixes reach (`PrefGood`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

theorem roImpl_mono {α : Type} : ∀ (oa : OracleComp (unifSpec + (H →ₒ Chal)) α)
    (σ : Cache H Chal), ∀ z ∈ support ((simulateQ roImpl oa).run σ),
      ∀ h, (σ h).isSome → (z.2 h).isSome := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro σ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact fun _ h => h
  | query_bind t f ih =>
    intro σ z hz h hh
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine ih y.1 y.2 z hz h ?_
    rcases t with k | x
    · rw [roImpl_coin_support k σ y hy]; exact hh
    · cases hc : σ x with
      | some v =>
        simp only [roImpl, roStep, StateT.run_bind, StateT.run_get, pure_bind, hc,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy; exact hh
      | none =>
        simp only [roImpl, roStep, StateT.run_bind, StateT.run_get, pure_bind, hc,
          StateT.run_lift, bind_assoc, StateT.run_modify, StateT.run_pure,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
        obtain ⟨v, -, rfl⟩ := hy
        by_cases e : h = x
        · subst e; simp
        · simpa [Function.update_of_ne e] using hh

theorem roImpl_size {α : Type} : ∀ (oa : OracleComp (unifSpec + (H →ₒ Chal)) α) (q n : ℕ)
    (σ : Cache H Chal), IsQueryBoundP oa (· matches .inr _) q → CacheSize σ n →
      ∀ z ∈ support ((simulateQ roImpl oa).run σ), CacheSize z.2 (n + q) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro q n σ _ hσ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨l, hl, hm⟩ := hσ
    exact ⟨l, by omega, hm⟩
  | query_bind t f ih =>
    intro q n σ hq hσ z hz
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rcases t with k | x
    · have e := roImpl_coin_support k σ y hy
      have := ih y.1 q n y.2 (by simpa using hq.2 y.1) (e ▸ hσ) z hz
      exact this
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hq.1; simp at this; omega⟩
      obtain ⟨l, hl, hm⟩ := hσ
      have hy' : CacheSize y.2 (n + 1) := ⟨x :: l, by simp; omega, fun h' hh' =>
        (roStep_support x σ y hy h' hh').elim (fun e => e ▸ List.mem_cons_self)
          (fun hh => List.mem_cons_of_mem _ (hm h' hh))⟩
      have := ih y.1 q' (n + 1) y.2 (by simpa using hq.2 y.1) hy' z hz
      rwa [show n + 1 + q' = n + (q' + 1) by omega] at this

/-- Intermediate states of a run are contained in a final one. -/
theorem prefGood_of_final (N : ℕ) : ∀ {n : ℕ} {β : Fin n → Type}
    (g : (i : Fin n) → OracleComp (unifSpec + (H →ₒ Chal)) (β i)) (σ : Cache H Chal),
    (∀ z ∈ support ((simulateQ roImpl (seqDep g)).run σ), CacheSize z.2 N) →
    PrefGood (fun σ => CacheSize σ N) g σ := by
  have up : ∀ {γ : Type} (oa : OracleComp (unifSpec + (H →ₒ Chal)) γ) (σ : Cache H Chal),
      (∀ z ∈ support ((simulateQ roImpl oa).run σ), CacheSize z.2 N) → CacheSize σ N := by
    intro γ oa σ h
    obtain ⟨z, hz⟩ := support_nonempty ((simulateQ roImpl oa).run σ)
    obtain ⟨l, hl, hm⟩ := h z hz
    exact ⟨l, hl, fun h' hh' => hm h' (roImpl_mono oa σ z hz h' hh')⟩
  intro n
  induction n with
  | zero => intro β g σ h; exact up _ σ h
  | succ n ih =>
    intro β g σ h
    refine ⟨up _ σ h, fun z hz => ih (β := fun i => β i.succ) (fun i => g i.succ) z.2
      fun w hw => ?_⟩
    have hmem : (Fin.cons z.1 w.1, w.2) ∈ support ((simulateQ roImpl (seqDep g)).run σ) := by
      simp only [seqDep, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
      exact ⟨z, hz, w, hw, rfl⟩
    exact h _ hmem

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.Hidden
import Socket.Proofs.S3.Cache

/-!
# P2.11 (S3′) New cache entries and unpredictable first messages

* `roImpl_new`: a run with at most `q` oracle queries caches at most `q` new points (a list);
* `commit_mem_le`: the hash input of an honest first message lies in a list of `L` points with
  probability at most `L·β` (`hashIn s` injective, `CommitPredictable β`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

theorem roImpl_new {α : Type} : ∀ (oa : OracleComp (unifSpec + (H →ₒ Chal)) α) (q : ℕ)
    (σ : Cache H Chal), IsQueryBoundP oa (· matches .inr _) q →
      ∀ z ∈ support ((simulateQ roImpl oa).run σ), ∃ l : List H, l.length ≤ q ∧
        ∀ h, (z.2 h).isSome → (σ h).isSome ∨ h ∈ l := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro q σ _ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], by simp, fun h hh => Or.inl hh⟩
  | query_bind t f ih =>
    intro q σ hq z hz
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rcases t with k | x
    · obtain ⟨l, hl, hm⟩ := ih y.1 q y.2 (by simpa using hq.2 y.1) z hz
      rw [roImpl_coin_support k σ y hy] at hm
      exact ⟨l, hl, hm⟩
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hq.1; simp at this; omega⟩
      obtain ⟨l, hl, hm⟩ := ih y.1 q' y.2 (by simpa using hq.2 y.1) z hz
      refine ⟨x :: l, by simp; omega, fun h hh => ?_⟩
      rcases hm h hh with e | e
      · rcases roStep_support x σ y hy h e with e' | e'
        · exact Or.inr (e' ▸ List.mem_cons_self)
        · exact Or.inl e'
      · exact Or.inr (List.mem_cons_of_mem _ e)

variable {Stmt Wit Commit St Resp Proof : Type} {relB : Stmt → Wit → Bool}

omit [SampleableType Chal] in
theorem commit_mem_le (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB)
    (hashIn : Stmt → Commit → H) (s : Stmt) (w : Wit) (hinj : Function.Injective (hashIn s))
    {β : ℝ≥0∞} (hcp : ∀ a₀, Pr{let x ← ep.ids.commit s w}[x.1 = a₀] ≤ β) (l : List H) :
    Pr{let x ← ep.ids.commit s w}[hashIn s x.1 ∈ l] ≤ l.length * β := by
  calc _ ≤ Pr{let x ← ep.ids.commit s w}[∃ h ∈ l.toFinset, hashIn s x.1 = h] :=
        prEvent_mono _ _ _ fun x hx => ⟨_, List.mem_toFinset.mpr hx, rfl⟩
    _ ≤ ∑ h ∈ l.toFinset, Pr{let x ← ep.ids.commit s w}[hashIn s x.1 = h] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _h ∈ l.toFinset, β := Finset.sum_le_sum fun h _ => by
        by_cases hex : ∃ a₀, hashIn s a₀ = h
        · obtain ⟨a₀, rfl⟩ := hex
          exact (prEvent_mono _ _ _ fun x hx => hinj hx).trans (hcp a₀)
        · push Not at hex
          exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun x => hex x.1) zero_le
    _ ≤ l.length * β := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast List.toFinset_card_le l

end Socket

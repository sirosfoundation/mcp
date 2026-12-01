-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Restrict
import Socket.Statements.Unforge
import Socket.Prover

/-!
# P1.16 Step 3 of (U): query bounds, phase 1's invariant, the nonce term

* `isQueryBoundP_cacheFirst`: the phase-2 prover asks the oracle at most as often as phase 2
  (phase 1's cached points are answered without a query).
* `phase1_inv`: after phase 1 the cache has at most `q₁` answered points (`CacheSize`), and every
  logged vector was signed by the game's issuer.
* `prEvent_nonceHit_le`: the nonce, drawn after phase 1, is bound by the statement of some cached
  hash input with probability at most `q₁·(Σ_i ν_i)/|Nonce|` (`hashIn_inj`, `NonceBound`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

omit [DecidableEq H] [SampleableType Chal] in
/-- The phase-2 prover's query bound. -/
theorem isQueryBoundP_cacheFirst {α : Type} (σ : Cache H Chal) :
    ∀ (oa : OracleComp (unifSpec + (H →ₒ Chal)) α) (n : ℕ),
      IsQueryBoundP oa (· matches .inr _) n →
        IsQueryBoundP (simulateQ (cacheFirst σ) oa) (· matches .inr _) n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _; simp
  | query_bind t f ih =>
    intro n hq
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with k | h
    · simp only [cacheFirst]
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp), fun u => ?_⟩
      simpa using ih u n (by simpa using hq.2 u)
    · have hn : 0 < n := by simpa using hq.1
      cases hσ : σ h with
      | some c =>
        simp only [cacheFirst, hσ, pure_bind]
        exact (ih c (n - 1) (by simpa using hq.2 c)).mono (Nat.sub_le n 1)
      | none =>
        simp only [cacheFirst, hσ]
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr hn, fun u => ?_⟩
        simpa using ih u (n - 1) (by simpa using hq.2 u)

theorem roImpl_coin_support (k : ℕ) (σ₀ : Cache H Chal) (x)
    (hx : x ∈ support ((roImpl (D := H) (R := Chal) (.inl k)).run σ₀)) : x.2 = σ₀ := by
  simp only [roImpl, StateT.run_lift] at hx
  rw [mem_support_bind_iff] at hx
  obtain ⟨a, -, hx⟩ := hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  rw [hx]

theorem roStep_support (h : H) (σ₀ : Cache H Chal) (x)
    (hx : x ∈ support ((roStep (D := H) (R := Chal) h).run σ₀)) :
    ∀ h', (x.2 h').isSome → h' = h ∨ (σ₀ h').isSome := by
  intro h' hh'
  cases hc : σ₀ h with
  | some v =>
    simp only [roStep, StateT.run_bind, StateT.run_get, pure_bind, hc, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact Or.inr hh'
  | none =>
    simp only [roStep, StateT.run_bind, StateT.run_get, pure_bind, hc, StateT.run_lift, bind_assoc,
      StateT.run_modify, StateT.run_pure] at hx
    rw [mem_support_bind_iff] at hx
    obtain ⟨r, -, hx⟩ := hx
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    by_cases e : h' = h
    · exact Or.inl e
    · simp only [Function.update_of_ne e] at hh'
      exact Or.inr hh'

variable {F G Msg : Type} {L : ℕ}

/-- **Phase 1's invariant**: the cache grows by at most one point per oracle query, and a logged
vector was signed. -/
theorem phase1_inv (issue : (Fin L → Msg) → Option (G × F)) {α : Type} :
    ∀ (oa : OracleComp (Phase1Spec H Chal F G Msg L) α) (n : ℕ),
      IsQueryBoundP oa (· matches .inl (.inr _)) n →
      ∀ (σ₀ : Cache H Chal) (log₀ : List (Fin L → Msg)) (l₀ : List H),
        (∀ h, (σ₀ h).isSome → h ∈ l₀) →
      ∀ z ∈ support ((simulateQ (phase1Impl issue) oa).run (σ₀, log₀)),
        (∃ l : List H, l.length ≤ l₀.length + n ∧ ∀ h, (z.2.1 h).isSome → h ∈ l) ∧
          ∀ M ∈ z.2.2, M ∈ log₀ ∨ (issue M).isSome := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ σ₀ log₀ l₀ hσ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨⟨l₀, by omega, hσ⟩, fun M hM => Or.inl hM⟩
  | query_bind t f ih =>
    intro n hq σ₀ log₀ l₀ hσ z hz
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hs, hz⟩ := hz
    rcases t with (k | h) | M
    · simp only [phase1Impl, StateT.run] at hs
      rw [mem_support_bind_iff] at hs
      obtain ⟨x, hx, hs⟩ := hs
      rw [support_pure, Set.mem_singleton_iff] at hs
      subst hs
      have e : x.2 = σ₀ := roImpl_coin_support k σ₀ x hx
      rw [e] at hz
      exact ih x.1 n (by simpa using hq.2 x.1) σ₀ log₀ l₀ hσ z hz
    · have hn : 0 < n := by simpa using hq.1
      simp only [phase1Impl, StateT.run] at hs
      rw [mem_support_bind_iff] at hs
      obtain ⟨x, hx, hs⟩ := hs
      rw [support_pure, Set.mem_singleton_iff] at hs
      subst hs
      have hx' := roStep_support h σ₀ x hx
      obtain ⟨⟨l, hl, hlσ⟩, hlog⟩ := ih x.1 (n - 1) (by simpa using hq.2 x.1) x.2 log₀ (h :: l₀)
        (fun h' hh' => (hx' h' hh').elim (fun e => e ▸ List.mem_cons_self)
          (fun hh => List.mem_cons_of_mem _ (hσ h' hh))) z hz
      exact ⟨⟨l, by simp only [List.length_cons] at hl; omega, hlσ⟩, hlog⟩
    · have hq' := ih us.1 n (by simpa using hq.2 us.1)
      simp only [phase1Impl, StateT.run] at hs
      cases hi : issue M with
      | some sig =>
        simp only [hi, support_pure, Set.mem_singleton_iff] at hs
        subst hs
        obtain ⟨hl, hlog⟩ := hq' σ₀ (M :: log₀) l₀ hσ z hz
        refine ⟨hl, fun M' hM' => ?_⟩
        rcases hlog M' hM' with h' | h'
        · rcases List.mem_cons.mp h' with rfl | h'
          · exact Or.inr (by simp [hi])
          · exact Or.inl h'
        · exact Or.inr h'
      | none =>
        simp only [hi, support_pure, Set.mem_singleton_iff] at hs
        subst hs
        exact hq' σ₀ log₀ l₀ hσ z hz

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {Out Nonce : Type}

/-- The nonce is bound by the statement of some cached hash input. -/
def NonceHit (S : StarSetting m Stmt Proof Commit H Chal Out)
    (binds : (i : Fin m) → Stmt i → Nonce → Prop) (σ : Cache H Chal) (n : Nonce) : Prop :=
  ∃ i h, (σ h).isSome ∧ ∃ s c, h = S.hashIn i s c ∧ binds i s n

omit [DecidableEq H] [SampleableType Chal] in
open Classical in
/-- **The nonce term.** -/
theorem prEvent_nonceHit_le [SampleableType Nonce] [Fintype Nonce]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (binds : (i : Fin m) → Stmt i → Nonce → Prop)
    (ν : Fin m → ℕ) (hν : ∀ i s, (Finset.univ.filter fun n => binds i s n).card ≤ ν i)
    (σ : Cache H Chal) (q₁ : ℕ) (hσ : CacheSize σ q₁) :
    Pr{let n ← $ᵗ Nonce}[NonceHit S binds σ n] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce := by
  obtain ⟨l, hl, hmem⟩ := hσ
  let Hit : H → Fin m → Nonce → Prop := fun h i n => ∃ s c, h = S.hashIn i s c ∧ binds i s n
  have hone : ∀ h i, Pr{let n ← $ᵗ Nonce}[Hit h i n] ≤ (ν i : ℝ≥0∞) / Fintype.card Nonce := by
    intro h i
    rw [SampleableType.prEvent_uniformSample]
    refine ENNReal.div_le_div_right ?_ _
    norm_cast
    by_cases hex : ∃ s c, h = S.hashIn i s c
    · obtain ⟨s₀, c₀, rfl⟩ := hex
      refine le_trans (Finset.card_le_card fun n hn => ?_) (hν i s₀)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
      obtain ⟨s, c, e, hb⟩ := hn
      rwa [(S.hashIn_inj i _ _ _ _ e).1]
    · have : (Finset.univ.filter fun n => Hit h i n) = ∅ := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨s, c, e, -⟩
        exact hex ⟨s, c, e⟩
      rw [this]
      simp
  calc Pr{let n ← $ᵗ Nonce}[NonceHit S binds σ n]
      ≤ Pr{let n ← $ᵗ Nonce}[∃ h ∈ l.toFinset, ∃ i ∈ Finset.univ, Hit h i n] := by
        refine prEvent_mono _ _ _ fun n hn => ?_
        obtain ⟨i, h, hh, hit⟩ := hn
        exact ⟨h, List.mem_toFinset.mpr (hmem h hh), i, Finset.mem_univ _, hit⟩
    _ ≤ ∑ h ∈ l.toFinset, Pr{let n ← $ᵗ Nonce}[∃ i ∈ Finset.univ, Hit h i n] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ ∑ h ∈ l.toFinset, ∑ i, (ν i : ℝ≥0∞) / Fintype.card Nonce :=
        Finset.sum_le_sum fun h _ => (prEvent_exists_finset_le _ _ _).trans
          (Finset.sum_le_sum fun i _ => hone h i)
    _ = l.toFinset.card * ((∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce) := by
        simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ q₁ * ((∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce) := by
        gcongr
        exact_mod_cast (List.toFinset_card_le l).trans hl
    _ = _ := by rw [Nat.cast_sum, mul_div_assoc]

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S3.Game

/-!
# P2.7 (S3) One hybrid step and the chain

* `tv_hyb_succ`: `hyb k` and `hyb (k+1)` are within `Σ_i b_i(N)` (`tv_oneDiff`; the differing
  presentation is `onePres` from the state reached, which has room for one presentation);
* `tv_hyb_chain`: `hyb 0` and `hyb j` are within `j·Σ_i b_i(N)` (triangle inequality).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

theorem PrivKind.bound_mono (k : PrivKind) {n N : ℕ} (h : n ≤ N) : k.bound n ≤ k.bound N := by
  cases k with
  | perfect => exact le_rfl
  | stat δ β =>
    simp only [PrivKind.bound]
    gcongr

omit [DecidableEq H] [DecidableEq Chal] [SampleableType Chal] in
theorem CacheSize.mono {σ : Cache H Chal} {n N : ℕ} (hσ : CacheSize σ n) (h : n ≤ N) :
    CacheSize σ N := by
  obtain ⟨l, hl, hm⟩ := hσ
  exact ⟨l, by omega, hm⟩

variable (h : Honest S) (Adm : h.Req → h.Cred → h.Cred → Prop) (pairs : List (h.Cred × h.Cred))
  (priv : Fin m → PrivKind) (Qp : ℕ)

omit [DecidableEq Chal] in
open Classical in
theorem presImpl_size (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)
    (b : Bool) (q : h.Req × ℕ) (σ : Cache H Chal) (n : ℕ) (hσ : CacheSize σ n) :
    ∀ z ∈ support ((presImpl (Out := Out) h Adm pairs b q).run σ), CacheSize z.2 (n + Qp) := by
  intro z hz
  simp only [presImpl] at hz
  cases hp : pairs[q.2]? with
  | none =>
    rw [hp] at hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hσ.mono (by omega)
  | some c =>
    rw [hp] at hz
    obtain ⟨c₀, c₁⟩ := c
    by_cases ha : Adm q.1 c₀ c₁
    · simp only [ha, ↓reduceIte] at hz
      exact roImpl_size _ Qp n σ (hQ _ _) hσ z hz
    · simp only [ha, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hσ.mono (by omega)

omit [DecidableEq Chal] in
open Classical in
theorem presImpl_tv (hpriv : ∀ i, (priv i).Holds (h.rel i) (h.prover i))
    (hval : ∀ req c₀ c₁, Adm req c₀ c₁ → h.Valid req c₀ ∧ h.Valid req c₁)
    (hhid : ∀ req c₀ c₁, Adm req c₀ c₁ →
      (h.pub req c₀ <$> h.sampleOpn c₀) =ᵈ (h.pub req c₁ <$> h.sampleOpn c₁))
    (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)
    (q : h.Req × ℕ) (σ : Cache H Chal) (n : ℕ) (hσ : CacheSize σ n) :
    letI : MeasurableSpace (Option Out × Cache H Chal) := ⊤
    measureETVDist ((presImpl h Adm pairs false q).run σ) ((presImpl h Adm pairs true q).run σ) ≤
      ∑ i, (priv i).bound (n + Qp) := by
  let : MeasurableSpace (Option Out × Cache H Chal) := ⊤
  simp only [presImpl]
  cases hp : pairs[q.2]? with
  | none => simp
  | some c =>
    obtain ⟨c₀, c₁⟩ := c
    by_cases ha : Adm q.1 c₀ c₁
    · simp only [ha, ↓reduceIte, Bool.false_eq_true]
      exact onePres h Adm priv Qp hpriv hval hhid hQ q.1 c₀ c₁ ha σ n hσ
    · simp [ha]

omit [DecidableEq Chal] in
/-- **One hybrid step.** -/
theorem tv_hyb_succ (hpriv : ∀ i, (priv i).Holds (h.rel i) (h.prover i))
    (hval : ∀ req c₀ c₁, Adm req c₀ c₁ → h.Valid req c₀ ∧ h.Valid req c₁)
    (hhid : ∀ req c₀ c₁, Adm req c₀ c₁ →
      (h.pub req c₀ <$> h.sampleOpn c₀) =ᵈ (h.pub req c₁ <$> h.sampleOpn c₁))
    (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp) (k N : ℕ)
    {α : Type} (oa : OracleComp (GSpec H Chal h.Req Out) α) (qr qq : ℕ)
    (s : Cache H Chal × ℕ) (n : ℕ)
    (hr : IsQueryBoundP oa (· matches .inl (.inr _)) qr)
    (hp : IsQueryBoundP oa (· matches .inr _) qq) (hs : CacheSize s.1 n)
    (hN : n + qr + qq * Qp ≤ N) :
    letI : MeasurableSpace (α × (Cache H Chal × ℕ)) := ⊤
    measureETVDist ((simulateQ (hyb h Adm pairs k) oa).run s)
      ((simulateQ (hyb h Adm pairs (k + 1)) oa).run s) ≤ ∑ i, (priv i).bound N := by
  refine tv_oneDiff (hyb h Adm pairs k) (hyb h Adm pairs (k + 1)) _ _ Prod.snd k
    (fun s n => CacheSize s.1 n) Qp N _ (fun t s hd => ?_) (fun t s z hz => ?_)
    (fun t s n hs z hz => ?_) (fun t s n ht hk hs hn => ?_) oa qr qq s n hr hp hs hN
  · rcases t with t | q
    · rfl
    · have hne : s.2 ≠ k := fun e => hd ⟨rfl, e⟩
      have : decide (s.2 < k) = decide (s.2 < k + 1) := by
        rw [decide_eq_decide]; omega
      simp only [hyb, StateT.run_mk, this]
  · rcases t with t | q
    · simp only [hyb, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, -, rfl⟩ := hz
      simp
    · simp only [hyb, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, -, rfl⟩ := hz
      simp
  · rcases t with (c | x) | q
    · simp only [hyb, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simpa [roImpl_coin_support c s.1 w hw] using hs
    · simp only [hyb, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨l, hl, hm⟩ := hs
      refine ⟨x :: l, by simp; omega, fun h' hh' => ?_⟩
      rcases roStep_support x s.1 w hw h' hh' with e | e
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm h' e)
    · simp only [hyb, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simpa using presImpl_size h Adm pairs Qp hQ _ q s.1 n hs w hw
  · let : MeasurableSpace (Option Out × Cache H Chal) := ⊤
    let : MeasurableSpace (Option Out × (Cache H Chal × ℕ)) := ⊤
    rcases t with t | q
    · simp at ht
    · have hk' : decide (s.2 < k) = false := by simp [hk]
      have hk'' : decide (s.2 < k + 1) = true := by simp [hk]
      simp only [hyb, StateT.run_mk, hk', hk'']
      let : MeasurableSpace ((GSpec H Chal h.Req Out).Range (Sum.inr q) × Cache H Chal × ℕ) := ⊤
      let : MeasurableSpace ((GSpec H Chal h.Req Out).Range (Sum.inr q) × Cache H Chal) := ⊤
      refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ?_
      refine (presImpl_tv h Adm pairs priv Qp hpriv hval hhid hQ q s.1 n hs).trans ?_
      exact Finset.sum_le_sum fun i _ => (priv i).bound_mono hn

omit [DecidableEq Chal] in
/-- **The chain of hybrids.** -/
theorem tv_hyb_chain (hpriv : ∀ i, (priv i).Holds (h.rel i) (h.prover i))
    (hval : ∀ req c₀ c₁, Adm req c₀ c₁ → h.Valid req c₀ ∧ h.Valid req c₁)
    (hhid : ∀ req c₀ c₁, Adm req c₀ c₁ →
      (h.pub req c₀ <$> h.sampleOpn c₀) =ᵈ (h.pub req c₁ <$> h.sampleOpn c₁))
    (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp) (N : ℕ)
    {α : Type} (oa : OracleComp (GSpec H Chal h.Req Out) α) (qr qq : ℕ)
    (s : Cache H Chal × ℕ) (n : ℕ)
    (hr : IsQueryBoundP oa (· matches .inl (.inr _)) qr)
    (hp : IsQueryBoundP oa (· matches .inr _) qq) (hs : CacheSize s.1 n)
    (hN : n + qr + qq * Qp ≤ N) : ∀ j : ℕ,
    letI : MeasurableSpace (α × (Cache H Chal × ℕ)) := ⊤
    measureETVDist ((simulateQ (hyb h Adm pairs 0) oa).run s)
      ((simulateQ (hyb h Adm pairs j) oa).run s) ≤ j * ∑ i, (priv i).bound N := by
  let : MeasurableSpace (α × (Cache H Chal × ℕ)) := ⊤
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    refine (measureETVDist_triangle _ ((simulateQ (hyb h Adm pairs j) oa).run s) _).trans ?_
    refine (add_le_add ih (tv_hyb_succ h Adm pairs priv Qp hpriv hval hhid hQ j N oa qr qq s n
      hr hp hs hN)).trans (le_of_eq ?_)
    push_cast
    ring

end Socket

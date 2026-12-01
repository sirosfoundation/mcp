-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.Game

/-!
# P3.21 (S3′_T) One hybrid step and the chain

`zkImplT_size`: a presentation, real or simulated, grows the cache by at most `Q_p` points.
**`tv_zhybT_succ`**: `zhybT j` and `zhybT (j+1)` differ in the presentation with counter `j`; after
it, both answer as the real game, a program with at most `q_r + q_q·Q_p` oracle queries
(`reifyT_run`, `isQueryBoundP_reifyT`), so `zkPresT_tv` bounds the step (`tv_oneDiff_out`).
**`tv_zhybT_chain`**: `j` steps, by the triangle inequality.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {np : ℕ} {PStmt PProof : Fin np → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]
variable {h : HonestT np PStmt PProof H Chal Out}

omit [DecidableEq Chal] in
theorem zkImplT_size (Z : ZKSetupT h) (hprov : ∀ t, h.prover t = (Z.rp t).prove (Z.hin t))
    {Qp : ℕ} (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)
    (k : Z.K) (b : Bool) (q : h.Req × Z.Data) (σ : Cache H Chal) (n : ℕ) (hσ : CacheSize σ n) :
    ∀ z ∈ support ((Z.zkImpl k b q).run σ), CacheSize z.2 (n + Qp) := by
  intro z hz
  by_cases ha : Z.Adm q.1 q.2
  · cases b
    · simp only [ZKSetupT.zkImpl, ha, ↓reduceIte, Bool.false_eq_true, StateT.run_bind,
        StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hz
      obtain ⟨cred, -, hz⟩ := hz
      exact roImpl_size _ Qp n σ (hQ _ _) hσ z hz
    · simp only [ZKSetupT.zkImpl, ha, ↓reduceIte] at hz
      exact cacheSize_mono (simPresentT_size Z k q.1 _ σ n hσ z hz)
        (by have := sum_min_leT Z hprov hQ k q.1 q.2; omega)
  · simp only [ZKSetupT.zkImpl, ha, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact cacheSize_mono hσ (by omega)

omit [DecidableEq Chal] in
theorem zhybT_cnt (Z : ZKSetupT h) (k : Z.K) (j : ℕ)
    (pP : (ZSpec H Chal h.Req Z.Data Out).Domain → Prop) [DecidablePred pP]
    (hpP : ∀ t, pP t ↔ t.isRight) (t : (ZSpec H Chal h.Req Z.Data Out).Domain)
    (s : Cache H Chal × ℕ) : ∀ z ∈ support ((zhybT Z k j t).run s),
      z.2.2 = s.2 + if pP t then 1 else 0 := by
  intro z hz
  rcases t with t | q
  · simp only [zhybT, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    simp [hpP]
  · simp only [zhybT, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    simp [hpP]

variable (Z : ZKSetupT h) (ζ : Fin np → ℝ≥0∞) (β : (t : Fin np) → Fin (Z.μ t) → ℝ≥0∞) (Qp : ℕ)
  (hprov : ∀ t, h.prover t = (Z.rp t).prove (Z.hin t))
  (hrel : ∀ t s w, h.rel t s w ↔ Z.relB t s w = true)
  (hinj : ∀ t s, Function.Injective (fun p : (r : Fin (Z.μ t)) × Z.Pre t r => Z.hin t p.1 s p.2))
  (hzk : ∀ t k d req, Z.Adm req d → ∀ cred ∈ support (Z.issue k d),
    ∀ o ∈ support (h.sampleOpn cred),
    letI : MeasurableSpace (Option (((r : Fin (Z.μ t)) → Z.Pre t r × Chal) × Z.Resp t)) := ⊤
    measureETVDist ((Z.rp t).honestExecution (h.stmt t (h.pub req cred o)) (h.wit t cred o))
      (Z.sim t k (h.stmt t (h.pub req cred o))) ≤ ζ t)
  (hrp : ∀ t, (Z.rp t).RoundPredictable (Z.relB t) (β t))
  (hpub : ∀ k req d, Z.Adm req d → (do
    let cred ← Z.issue k d
    let o ← h.sampleOpn cred
    pure (h.pub req cred o)) =ᵈ Z.simPub k req (Z.pubIn req d))
  (hval : ∀ k req d, Z.Adm req d → ∀ cred ∈ support (Z.issue k d), h.Valid req cred)
  (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)

include hprov hrel hinj hzk hrp hpub hval hQ in
omit [DecidableEq Chal] in
/-- **One hybrid step.** -/
theorem tv_zhybT_succ (k : Z.K) (j N : ℕ) (oa : OracleComp (ZSpec H Chal h.Req Z.Data Out) Bool)
    (qr qq : ℕ) (s : Cache H Chal × ℕ) (n : ℕ)
    (hr : IsQueryBoundP oa (· matches .inl (.inr _)) qr)
    (hp : IsQueryBoundP oa (· matches .inr _) qq) (hs : CacheSize s.1 n)
    (hN : n + qr + qq * Qp ≤ N) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist (Prod.fst <$> (simulateQ (zhybT Z k j) oa).run s)
      (Prod.fst <$> (simulateQ (zhybT Z k (j + 1)) oa).run s) ≤
      ∑ t, ((Z.rp t).tries : ℝ≥0∞) * (ζ t + N * ∑ r, β t r) := by
  refine tv_oneDiff_out (zhybT Z k j) (zhybT Z k (j + 1)) _ _ Prod.snd j
    (fun s n => CacheSize s.1 n) Qp N _ (fun t s hd => ?_)
    (zhybT_cnt Z k j _ fun t => by rcases t with _ | _ <;> simp)
    (zhybT_cnt Z k (j + 1) _ fun t => by rcases t with _ | _ <;> simp) (fun t s n hs z hz => ?_)
    (fun t s n ht hk hs f qr qq hfr hfp hn => ?_) oa qr qq s n hr hp hs hN
  · rcases t with t | q
    · rfl
    · have hne : s.2 ≠ j := fun e => hd ⟨rfl, e⟩
      have : decide (s.2 < j) = decide (s.2 < j + 1) := by
        rw [decide_eq_decide]; omega
      simp only [zhybT, StateT.run_mk, this]
  · rcases t with (c | x) | q
    · simp only [zhybT, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simpa [roImpl_coin_support c s.1 w hw] using hs
    · simp only [zhybT, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨l, hl, hm⟩ := hs
      refine ⟨x :: l, by simp; omega, fun h' hh' => ?_⟩
      rcases roStep_support x s.1 w hw h' hh' with e | e
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm h' e)
    · simp only [zhybT, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simpa using zkImplT_size Z hprov hQ k _ q s.1 n hs w hw
  · rcases t with t | q
    · simp at ht
    · have hk' : decide (s.2 < j) = false := by simp [hk]
      have hk'' : decide (s.2 < j + 1) = true := by simp [hk]
      simp only [zhybT, StateT.run_mk, hk', hk'', bind_map_left]
      have hc : ∀ u σ', Prod.fst <$> (simulateQ (zhybT Z k (j + 1)) (f u)).run (σ', s.2 + 1) =
          Prod.fst <$> (simulateQ roImpl (simulateQ (realRT Z k) (f u))).run σ' := by
        intro u σ'
        rw [← reifyT_run, ← zhybT_after Z k (j + 1) (f u) (σ', s.2 + 1) (by simp; omega),
          Functor.map_map]
        rfl
      simp only [hc]
      by_cases ha : Z.Adm q.1 q.2
      · have eR : (Z.zkImpl k false q).run s.1 = Z.issue k q.2 >>= fun cred =>
            (simulateQ roImpl (h.present q.1 cred)).run s.1 := by
          simp only [ZKSetupT.zkImpl, ha, ↓reduceIte, Bool.false_eq_true, StateT.run_bind,
            StateT.run_lift, bind_assoc, pure_bind]
        have eS : (Z.zkImpl k true q).run s.1 =
            (Z.simPresent k q.1 (Z.pubIn q.1 q.2)).run s.1 := by
          simp only [ZKSetupT.zkImpl, ha, ↓reduceIte]
        rw [eR, eS]
        exact zkPresT_tv Z ζ β Qp N hprov hrel hinj hzk hrp hpub hval hQ k q.1 q.2 ha
          (fun o => simulateQ (realRT Z k) (f o)) (qr + qq * Qp)
          (fun o => isQueryBoundP_reifyT Z k hQ (f o) qr qq (hfr o) (hfp o)) s.1 n hs (by omega)
      · have e : (Z.zkImpl k false q).run s.1 = (Z.zkImpl k true q).run s.1 := by
          simp only [ZKSetupT.zkImpl, ha, ↓reduceIte]
        rw [e, measureETVDist_self]
        exact zero_le

include hprov hrel hinj hzk hrp hpub hval hQ in
omit [DecidableEq Chal] in
/-- **The chain of hybrids.** -/
theorem tv_zhybT_chain (k : Z.K) (N : ℕ) (oa : OracleComp (ZSpec H Chal h.Req Z.Data Out) Bool)
    (qr qq : ℕ) (s : Cache H Chal × ℕ) (n : ℕ)
    (hr : IsQueryBoundP oa (· matches .inl (.inr _)) qr)
    (hp : IsQueryBoundP oa (· matches .inr _) qq) (hs : CacheSize s.1 n)
    (hN : n + qr + qq * Qp ≤ N) : ∀ j : ℕ,
    letI : MeasurableSpace Bool := ⊤
    measureETVDist (Prod.fst <$> (simulateQ (zhybT Z k 0) oa).run s)
      (Prod.fst <$> (simulateQ (zhybT Z k j) oa).run s) ≤
      j * ∑ t, ((Z.rp t).tries : ℝ≥0∞) * (ζ t + N * ∑ r, β t r) := by
  let : MeasurableSpace Bool := ⊤
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    refine (measureETVDist_triangle _ (Prod.fst <$> (simulateQ (zhybT Z k j) oa).run s) _).trans ?_
    refine (add_le_add ih (tv_zhybT_succ Z ζ β Qp hprov hrel hinj hzk hrp hpub hval hQ k j N oa qr qq
      s n hr hp hs hN)).trans (le_of_eq ?_)
    push_cast
    ring

end Socket

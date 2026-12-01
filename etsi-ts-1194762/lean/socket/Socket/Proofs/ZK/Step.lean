-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.Game

/-!
# P2.20 (S3′) One hybrid step and the chain

`zkImpl_size`: a presentation, real or simulated, grows the cache by at most `Q_p` points.
**`tv_zhyb_succ`**: `zhyb j` and `zhyb (j+1)` differ in the presentation with counter `j`; after
it, both answer as the real game, a program with at most `q_r + q_q·Q_p` oracle queries
(`reify_run`, `isQueryBoundP_reify`), so `zkPres_tv` bounds the step (`tv_oneDiff_out`).
**`tv_zhyb_chain`**: `j` steps, by the triangle inequality.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]
variable {h : Honest S}

omit [DecidableEq Chal] in
theorem zkImpl_size (Z : ZKSetup h) (hprov : ∀ i, h.prover i = (Z.ep i).prove (S.hashIn i))
    {Qp : ℕ} (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)
    (k : Z.K) (b : Bool) (q : h.Req × Z.Data) (σ : Cache H Chal) (n : ℕ) (hσ : CacheSize σ n) :
    ∀ z ∈ support ((Z.zkImpl k b q).run σ), CacheSize z.2 (n + Qp) := by
  intro z hz
  by_cases ha : Z.Adm q.1 q.2
  · cases b
    · simp only [ZKSetup.zkImpl, ha, ↓reduceIte, Bool.false_eq_true, StateT.run_bind,
        StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hz
      obtain ⟨cred, -, hz⟩ := hz
      exact roImpl_size _ Qp n σ (hQ _ _) hσ z hz
    · simp only [ZKSetup.zkImpl, ha, ↓reduceIte] at hz
      exact cacheSize_mono (simPresent_size Z k q.1 _ σ n hσ z hz)
        (by have := sum_min_le Z hprov hQ k q.1 q.2; omega)
  · simp only [ZKSetup.zkImpl, ha, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact cacheSize_mono hσ (by omega)

omit [DecidableEq Chal] in
theorem zhyb_cnt (Z : ZKSetup h) (k : Z.K) (j : ℕ)
    (pP : (ZSpec H Chal h.Req Z.Data Out).Domain → Prop) [DecidablePred pP]
    (hpP : ∀ t, pP t ↔ t.isRight) (t : (ZSpec H Chal h.Req Z.Data Out).Domain)
    (s : Cache H Chal × ℕ) : ∀ z ∈ support ((zhyb Z k j t).run s),
      z.2.2 = s.2 + if pP t then 1 else 0 := by
  intro z hz
  rcases t with t | q
  · simp only [zhyb, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    simp [hpP]
  · simp only [zhyb, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    simp [hpP]

variable (Z : ZKSetup h) (ζ β : Fin m → ℝ≥0∞) (Qp : ℕ)
  (hprov : ∀ i, h.prover i = (Z.ep i).prove (S.hashIn i))
  (hrel : ∀ i s w, h.rel i s w ↔ Z.relB i s w = true)
  (hzk : ∀ i k d req, Z.Adm req d → ∀ cred ∈ support (Z.issue k d),
    ∀ o ∈ support (h.sampleOpn cred),
    letI : MeasurableSpace (Option (Commit i × Chal × Z.Resp i)) := ⊤
    measureETVDist ((Z.ep i).ids.honestExecution (h.stmt i (h.pub req cred o)) (h.wit i cred o))
      (Z.sim i k (h.stmt i (h.pub req cred o))) ≤ ζ i)
  (hcp : ∀ i, CommitPredictable (Z.ep i) (β i))
  (hpub : ∀ k req d, Z.Adm req d → (do
    let cred ← Z.issue k d
    let o ← h.sampleOpn cred
    pure (h.pub req cred o)) =ᵈ Z.simPub k req (Z.pubIn req d))
  (hval : ∀ k req d, Z.Adm req d → ∀ cred ∈ support (Z.issue k d), h.Valid req cred)
  (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)

include hprov hrel hzk hcp hpub hval hQ in
omit [DecidableEq Chal] in
/-- **One hybrid step.** -/
theorem tv_zhyb_succ (k : Z.K) (j N : ℕ) (oa : OracleComp (ZSpec H Chal h.Req Z.Data Out) Bool)
    (qr qq : ℕ) (s : Cache H Chal × ℕ) (n : ℕ)
    (hr : IsQueryBoundP oa (· matches .inl (.inr _)) qr)
    (hp : IsQueryBoundP oa (· matches .inr _) qq) (hs : CacheSize s.1 n)
    (hN : n + qr + qq * Qp ≤ N) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist (Prod.fst <$> (simulateQ (zhyb Z k j) oa).run s)
      (Prod.fst <$> (simulateQ (zhyb Z k (j + 1)) oa).run s) ≤
      ∑ i, ((Z.ep i).tries : ℝ≥0∞) * (ζ i + N * β i) := by
  refine tv_oneDiff_out (zhyb Z k j) (zhyb Z k (j + 1)) _ _ Prod.snd j
    (fun s n => CacheSize s.1 n) Qp N _ (fun t s hd => ?_)
    (zhyb_cnt Z k j _ fun t => by rcases t with _ | _ <;> simp)
    (zhyb_cnt Z k (j + 1) _ fun t => by rcases t with _ | _ <;> simp) (fun t s n hs z hz => ?_)
    (fun t s n ht hk hs f qr qq hfr hfp hn => ?_) oa qr qq s n hr hp hs hN
  · rcases t with t | q
    · rfl
    · have hne : s.2 ≠ j := fun e => hd ⟨rfl, e⟩
      have : decide (s.2 < j) = decide (s.2 < j + 1) := by
        rw [decide_eq_decide]; omega
      simp only [zhyb, StateT.run_mk, this]
  · rcases t with (c | x) | q
    · simp only [zhyb, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simpa [roImpl_coin_support c s.1 w hw] using hs
    · simp only [zhyb, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨l, hl, hm⟩ := hs
      refine ⟨x :: l, by simp; omega, fun h' hh' => ?_⟩
      rcases roStep_support x s.1 w hw h' hh' with e | e
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm h' e)
    · simp only [zhyb, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simpa using zkImpl_size Z hprov hQ k _ q s.1 n hs w hw
  · rcases t with t | q
    · simp at ht
    · have hk' : decide (s.2 < j) = false := by simp [hk]
      have hk'' : decide (s.2 < j + 1) = true := by simp [hk]
      simp only [zhyb, StateT.run_mk, hk', hk'', bind_map_left]
      have hc : ∀ u σ', Prod.fst <$> (simulateQ (zhyb Z k (j + 1)) (f u)).run (σ', s.2 + 1) =
          Prod.fst <$> (simulateQ roImpl (simulateQ (realR Z k) (f u))).run σ' := by
        intro u σ'
        rw [← reify_run, ← zhyb_after Z k (j + 1) (f u) (σ', s.2 + 1) (by simp; omega),
          Functor.map_map]
        rfl
      simp only [hc]
      by_cases ha : Z.Adm q.1 q.2
      · have eR : (Z.zkImpl k false q).run s.1 = Z.issue k q.2 >>= fun cred =>
            (simulateQ roImpl (h.present q.1 cred)).run s.1 := by
          simp only [ZKSetup.zkImpl, ha, ↓reduceIte, Bool.false_eq_true, StateT.run_bind,
            StateT.run_lift, bind_assoc, pure_bind]
        have eS : (Z.zkImpl k true q).run s.1 =
            (Z.simPresent k q.1 (Z.pubIn q.1 q.2)).run s.1 := by
          simp only [ZKSetup.zkImpl, ha, ↓reduceIte]
        rw [eR, eS]
        exact zkPres_tv Z ζ β Qp N hprov hrel hzk hcp hpub hval hQ k q.1 q.2 ha
          (fun o => simulateQ (realR Z k) (f o)) (qr + qq * Qp)
          (fun o => isQueryBoundP_reify Z k hQ (f o) qr qq (hfr o) (hfp o)) s.1 n hs (by omega)
      · have e : (Z.zkImpl k false q).run s.1 = (Z.zkImpl k true q).run s.1 := by
          simp only [ZKSetup.zkImpl, ha, ↓reduceIte]
        rw [e, measureETVDist_self]
        exact zero_le

include hprov hrel hzk hcp hpub hval hQ in
omit [DecidableEq Chal] in
/-- **The chain of hybrids.** -/
theorem tv_zhyb_chain (k : Z.K) (N : ℕ) (oa : OracleComp (ZSpec H Chal h.Req Z.Data Out) Bool)
    (qr qq : ℕ) (s : Cache H Chal × ℕ) (n : ℕ)
    (hr : IsQueryBoundP oa (· matches .inl (.inr _)) qr)
    (hp : IsQueryBoundP oa (· matches .inr _) qq) (hs : CacheSize s.1 n)
    (hN : n + qr + qq * Qp ≤ N) : ∀ j : ℕ,
    letI : MeasurableSpace Bool := ⊤
    measureETVDist (Prod.fst <$> (simulateQ (zhyb Z k 0) oa).run s)
      (Prod.fst <$> (simulateQ (zhyb Z k j) oa).run s) ≤
      j * ∑ i, ((Z.ep i).tries : ℝ≥0∞) * (ζ i + N * β i) := by
  let : MeasurableSpace Bool := ⊤
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    refine (measureETVDist_triangle _ (Prod.fst <$> (simulateQ (zhyb Z k j) oa).run s) _).trans ?_
    refine (add_le_add ih (tv_zhyb_succ Z ζ β Qp hprov hrel hzk hcp hpub hval hQ k j N oa qr qq
      s n hr hp hs hN)).trans (le_of_eq ?_)
    push_cast
    ring

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.SimEntry
import Socket.Proofs.ZK.Pres

/-!
# P3.19 (S3′_T) One presentation, real against simulated, with a continuation

* `sum_worst_leT`: the worst query counts of a presentation's provers sum to at most `Q_p`;
  `sum_min_leT`: so do the points a simulated presentation programs.
* **`zkPresT_tv`**: from a cache with `n₀` points, an honest presentation (issue, open, prove) and
  a simulated one, each followed by a continuation `G` with at most `R` queries, are within
  `Σ_t tries_t·(ζ_t + K·Σ_r β_{t,r})` when `n₀ + Q_p + R ≤ K`. The proofs are replaced one by one
  (`tv_seq_cont` with `entry_tvT`), then the public data is simulated exactly (`hpub`).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {n : ℕ} {PStmt PProof : Fin n → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]
variable {h : HonestT n PStmt PProof H Chal Out}

omit [DecidableEq H] [DecidableEq Chal] in
theorem sum_worst_leT (Z : ZKSetupT h) (hprov : ∀ t, h.prover t = (Z.rp t).prove (Z.hin t))
    {Qp : ℕ} (req : h.Req) (cred : h.Cred)
    (hQ : IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)
    (o : h.Opn) (ho : o ∈ support (h.sampleOpn cred)) :
    ∑ t, worstQT (Z.rp t) (h.stmt t (h.pub req cred o)) (h.wit t cred o) (Z.rp t).tries ≤ Qp := by
  simp only [HonestT.present] at hQ
  have h1 := isQueryBoundP_liftComp_bind _ _ Qp hQ o ho
  exact seqDep_path (β := fun t => Option (PProof t)) _ _ (fun t γ f N hN => by
    rw [hprov t] at hN
    exact fsRun_pathT (Z.rp t) (Z.hin t) _ _ f _ N hN) _ Qp h1

omit [DecidableEq H] [DecidableEq Chal] in
theorem sum_min_leT (Z : ZKSetupT h) (hprov : ∀ t, h.prover t = (Z.rp t).prove (Z.hin t))
    {Qp : ℕ} (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)
    (k : Z.K) (req : h.Req) (d : Z.Data) : ∑ t, min (Z.rp t).tries 1 * Z.μ t ≤ Qp := by
  classical
  obtain ⟨cred, -⟩ := support_nonempty (Z.issue k d)
  obtain ⟨o, ho⟩ := support_nonempty (h.sampleOpn cred)
  refine le_trans (Finset.sum_le_sum fun t _ => ?_)
    (sum_worst_leT Z hprov req cred (hQ req cred) o ho)
  unfold worstQT
  split_ifs
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact le_rfl

omit [DecidableEq Chal] in
/-- **One presentation, real against simulated, with a continuation.** -/
theorem zkPresT_tv (Z : ZKSetupT h) (ζ : Fin n → ℝ≥0∞) (β : (t : Fin n) → Fin (Z.μ t) → ℝ≥0∞)
    (Qp K : ℕ) (hprov : ∀ t, h.prover t = (Z.rp t).prove (Z.hin t))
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
    (k : Z.K) (req : h.Req) (d : Z.Data) (hadm : Z.Adm req d)
    (G : Option Out → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (R : ℕ)
    (hG : ∀ o, IsQueryBoundP (G o) (· matches .inr _) R)
    (σ : Cache H Chal) (n₀ : ℕ) (hσ : CacheSize σ n₀) (hK : n₀ + Qp + R ≤ K) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist
      ((Z.issue k d >>= fun cred => (simulateQ roImpl (h.present req cred)).run σ) >>= fun z =>
        Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2)
      ((Z.simPresent k req (Z.pubIn req d)).run σ >>= fun z =>
        Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2) ≤
      ∑ t, ((Z.rp t).tries : ℝ≥0∞) * (ζ t + K * ∑ r, β t r) := by
  classical
  let : MeasurableSpace Bool := ⊤
  let Φ : h.Pub → ProbComp Bool := fun pb =>
    (seqDep (β := fun t => Option (PProof t)) fun t =>
      Z.simEntry t k (h.stmt t pb) (Z.rp t).tries).run σ >>= fun z =>
        Prod.fst <$> (simulateQ roImpl (G ((allSome z.1).map (h.assemble pb)))).run z.2
  have eL : ((Z.issue k d >>= fun cred => (simulateQ roImpl (h.present req cred)).run σ) >>=
      fun z => Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2) =
      Z.issue k d >>= fun cred => h.sampleOpn cred >>= fun o => Prod.fst <$>
        (simulateQ roImpl (seqDep (β := fun t => Option (PProof t)) (fun t =>
          h.prover t (h.stmt t (h.pub req cred o)) (h.wit t cred o)) >>= fun rs =>
            G ((allSome rs).map (h.assemble (h.pub req cred o))))).run σ := by
    simp only [HonestT.present, simulateQ_bind, StateT.run_bind, roImpl_liftComp, bind_map_left,
      bind_assoc, map_bind, simulateQ_pure, StateT.run_pure, pure_bind]
  have eR : ((Z.simPresent k req (Z.pubIn req d)).run σ >>= fun z =>
      Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2) = Z.simPub k req (Z.pubIn req d) >>= Φ := by
    simp only [ZKSetupT.simPresent, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
      StateT.run_pure, Φ]
  have eM : (Z.issue k d >>= fun cred => h.sampleOpn cred >>= fun o => Φ (h.pub req cred o)) =ᵈ
      Z.simPub k req (Z.pubIn req d) >>= Φ := by
    have := EvalDistEq.bind (hpub k req d hadm) fun pb => (EvalDistEq.rfl : Φ pb =ᵈ Φ pb)
    simpa only [bind_assoc, pure_bind] using this
  rw [eL, eR, ← measureETVDist_congr EvalDistEq.rfl eM]
  refine tv_bind_same_le _ _ _ _ fun cred hcred => tv_bind_same_le _ _ _ _ fun o ho => ?_
  let s : (t : Fin n) → PStmt t := fun t => h.stmt t (h.pub req cred o)
  let w : (t : Fin n) → h.Wit t := fun t => h.wit t cred o
  have hsum : ∑ t, worstQT (Z.rp t) (s t) (w t) (Z.rp t).tries ≤ Qp :=
    sum_worst_leT Z hprov req cred (hQ req cred) o ho
  refine tv_seq_cont K (β := fun t => Option (PProof t)) (fun t => h.prover t (s t) (w t))
    (fun t => Z.simEntry t k (s t) (Z.rp t).tries)
    (fun t => worstQT (Z.rp t) (s t) (w t) (Z.rp t).tries)
    (fun t => ((Z.rp t).tries : ℝ≥0∞) * (ζ t + K * ∑ r, β t r)) (fun t => ?_)
    (fun t σ' j hσ' z hz => ?_) (fun t G' R' σ' k' hG' hσ' hk' => ?_)
    (fun rs => G ((allSome rs).map (h.assemble (h.pub req cred o)))) R σ n₀ (fun _ => hG _) hσ
    (by omega)
  · rw [hprov t]
    exact isQueryBoundP_fsRun_worstT _ _ _ _ _
  · refine cacheSize_mono (simEntryT_size Z t k (s t) _ σ' j hσ' z hz) ?_
    unfold worstQT
    split_ifs
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    · exact le_rfl
  · have hrb : Z.relB t (s t) (w t) = true :=
      (hrel t _ _).1 (hval k req d hadm cred hcred o ho t)
    have := entry_tvT (Z.rp t) (Z.hin t) (s t) (w t) (Z.sim t k (s t)) G' R' hG' (hinj t (s t))
      (hzk t k d req hadm cred hcred o ho) (hrp t (s t) (w t) hrb) k' (Z.rp t).tries σ' hσ'
    rw [eSimT_eq] at this
    rw [hprov t]
    refine this.trans ?_
    gcongr
    by_cases hA : CanAbortT (Z.rp t) (s t) (w t)
    · have hw : worstQT (Z.rp t) (s t) (w t) (Z.rp t).tries = (Z.rp t).tries * Z.μ t := by
        simp [worstQT, hA]
      rw [hw] at hk'
      simp only [hA, ↓reduceIte]
      exact_mod_cast (by omega : k' + ((Z.rp t).tries * Z.μ t + R') ≤ K)
    · simp only [hA, ↓reduceIte, add_zero]
      exact_mod_cast (by omega : k' ≤ K)

end Socket

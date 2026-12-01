-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.SimEntry

/-!
# P2.17 (S3′) One presentation, real against simulated, with a continuation

* `sum_worst_le`: the worst query counts of a presentation's provers sum to at most `Q_p`;
  `sum_min_le`: so do the points a simulated presentation programs.
* **`zkPres_tv`**: from a cache with `n` points, an honest presentation (issue, open, prove) and a
  simulated one, each followed by a continuation `G` with at most `R` queries, are within
  `Σ_i tries_i·(ζ_i + K·β_i)` when `n + Q_p + R ≤ K`. The proofs are replaced one by one
  (`tv_seq_cont` with `entry_tv`), then the public data is simulated exactly (`hpub`).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]
variable {h : Honest S}

omit [DecidableEq H] [DecidableEq Chal] in
theorem sum_worst_le (Z : ZKSetup h) (hprov : ∀ i, h.prover i = (Z.ep i).prove (S.hashIn i))
    {Qp : ℕ} (req : h.Req) (cred : h.Cred)
    (hQ : IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)
    (o : h.Opn) (ho : o ∈ support (h.sampleOpn cred)) :
    ∑ i, worstQ (Z.ep i) (h.stmt i (h.pub req cred o)) (h.wit i cred o) (Z.ep i).tries ≤ Qp := by
  simp only [Honest.present] at hQ
  have h1 := isQueryBoundP_liftComp_bind _ _ Qp hQ o ho
  exact seqDep_path (β := fun i => Option (Proof i)) _ _ (fun i γ f N hN => by
    rw [hprov i] at hN
    exact fsRun_path (Z.ep i) (S.hashIn i) _ _ f _ N hN) _ Qp h1

omit [DecidableEq H] [DecidableEq Chal] in
theorem sum_min_le (Z : ZKSetup h) (hprov : ∀ i, h.prover i = (Z.ep i).prove (S.hashIn i))
    {Qp : ℕ} (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)
    (k : Z.K) (req : h.Req) (d : Z.Data) : ∑ i, min (Z.ep i).tries 1 ≤ Qp := by
  obtain ⟨cred, -⟩ := support_nonempty (Z.issue k d)
  obtain ⟨o, ho⟩ := support_nonempty (h.sampleOpn cred)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_worst_le Z hprov req cred (hQ req cred) o ho)
  by_cases hA : CanAbort (Z.ep i) (h.stmt i (h.pub req cred o)) (h.wit i cred o)
  · rw [worstQ_pos _ _ _ hA]; omega
  · rw [worstQ_neg _ _ _ hA]

theorem tv_bind_same_le {X : Type} (mx : ProbComp X) (f g : X → ProbComp Bool) (c : ℝ≥0∞)
    (hfg : ∀ x ∈ support mx, letI : MeasurableSpace Bool := ⊤
      measureETVDist (f x) (g x) ≤ c) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist (mx >>= f) (mx >>= g) ≤ c := by
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace X := ⊤
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
    Measurable.of_discrete (fun _ => c) (ae_evalDist_of_forall_mem_support _ hfg)).trans ?_
  rw [lintegral_const]
  exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

omit [DecidableEq Chal] in
/-- **One presentation, real against simulated, with a continuation.** -/
theorem zkPres_tv (Z : ZKSetup h) (ζ β : Fin m → ℝ≥0∞) (Qp K : ℕ)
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
    (k : Z.K) (req : h.Req) (d : Z.Data) (hadm : Z.Adm req d)
    (G : Option Out → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (R : ℕ)
    (hG : ∀ o, IsQueryBoundP (G o) (· matches .inr _) R)
    (σ : Cache H Chal) (n : ℕ) (hσ : CacheSize σ n) (hK : n + Qp + R ≤ K) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist
      ((Z.issue k d >>= fun cred => (simulateQ roImpl (h.present req cred)).run σ) >>= fun z =>
        Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2)
      ((Z.simPresent k req (Z.pubIn req d)).run σ >>= fun z =>
        Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2) ≤
      ∑ i, ((Z.ep i).tries : ℝ≥0∞) * (ζ i + K * β i) := by
  let : MeasurableSpace Bool := ⊤
  let Φ : h.Pub → ProbComp Bool := fun pb =>
    (seqDep (β := fun i => Option (Proof i)) fun i =>
      Z.simEntry i k (h.stmt i pb) (Z.ep i).tries).run σ >>= fun z =>
        Prod.fst <$> (simulateQ roImpl (G ((allSome z.1).map (h.assemble pb)))).run z.2
  have eL : ((Z.issue k d >>= fun cred => (simulateQ roImpl (h.present req cred)).run σ) >>=
      fun z => Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2) =
      Z.issue k d >>= fun cred => h.sampleOpn cred >>= fun o => Prod.fst <$>
        (simulateQ roImpl (seqDep (β := fun i => Option (Proof i)) (fun i =>
          h.prover i (h.stmt i (h.pub req cred o)) (h.wit i cred o)) >>= fun rs =>
            G ((allSome rs).map (h.assemble (h.pub req cred o))))).run σ := by
    simp only [Honest.present, simulateQ_bind, StateT.run_bind, roImpl_liftComp, bind_map_left,
      bind_assoc, map_bind, simulateQ_pure, StateT.run_pure, pure_bind]
  have eR : ((Z.simPresent k req (Z.pubIn req d)).run σ >>= fun z =>
      Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2) = Z.simPub k req (Z.pubIn req d) >>= Φ := by
    simp only [ZKSetup.simPresent, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
      StateT.run_pure, Φ]
  have eM : (Z.issue k d >>= fun cred => h.sampleOpn cred >>= fun o => Φ (h.pub req cred o)) =ᵈ
      Z.simPub k req (Z.pubIn req d) >>= Φ := by
    have := EvalDistEq.bind (hpub k req d hadm) fun pb => (EvalDistEq.rfl : Φ pb =ᵈ Φ pb)
    simpa only [bind_assoc, pure_bind] using this
  rw [eL, eR, ← measureETVDist_congr EvalDistEq.rfl eM]
  refine tv_bind_same_le _ _ _ _ fun cred hcred => tv_bind_same_le _ _ _ _ fun o ho => ?_
  let s : (i : Fin m) → Stmt i := fun i => h.stmt i (h.pub req cred o)
  let w : (i : Fin m) → h.Wit i := fun i => h.wit i cred o
  have hsum : ∑ i, worstQ (Z.ep i) (s i) (w i) (Z.ep i).tries ≤ Qp :=
    sum_worst_le Z hprov req cred (hQ req cred) o ho
  refine tv_seq_cont K (β := fun i => Option (Proof i)) (fun i => h.prover i (s i) (w i))
    (fun i => Z.simEntry i k (s i) (Z.ep i).tries)
    (fun i => worstQ (Z.ep i) (s i) (w i) (Z.ep i).tries)
    (fun i => ((Z.ep i).tries : ℝ≥0∞) * (ζ i + K * β i)) (fun i => ?_) (fun i σ' j hσ' z hz => ?_)
    (fun i G' R' σ' k' hG' hσ' hk' => ?_) (fun rs => G ((allSome rs).map
      (h.assemble (h.pub req cred o)))) R σ n (fun _ => hG _) hσ (by omega)
  · rw [hprov i]
    exact isQueryBoundP_fsRun_worst _ _ _ _ _
  · refine cacheSize_mono (simEntry_size Z i k (s i) _ σ' j hσ' z hz) ?_
    by_cases hA : CanAbort (Z.ep i) (s i) (w i)
    · rw [worstQ_pos _ _ _ hA]; omega
    · rw [worstQ_neg _ _ _ hA]
  · have hinj : Function.Injective (S.hashIn i (s i)) := fun a b hab =>
      (S.hashIn_inj i _ _ _ _ hab).2
    have hrb : Z.relB i (s i) (w i) = true := (hrel i _ _).1 (hval k req d hadm cred hcred o ho i)
    have := entry_tv (Z.ep i) (S.hashIn i) (s i) (w i) (Z.sim i k (s i)) G' R' hG' hinj
      (hzk i k d req hadm cred hcred o ho) (fun a₀ => hcp i (s i) (w i) a₀ hrb) k'
      (Z.ep i).tries σ' hσ'
    rw [eSim_eq] at this
    rw [hprov i]
    refine this.trans ?_
    gcongr
    by_cases hA : CanAbort (Z.ep i) (s i) (w i)
    · have := worstQ_pos _ _ _ hA (Z.ep i).tries
      simp only [hA, ↓reduceIte]
      exact_mod_cast (by omega : k' + ((Z.ep i).tries + R') ≤ K)
    · simp only [hA, ↓reduceIte, add_zero]
      exact_mod_cast (by omega : k' ≤ K)

end Socket

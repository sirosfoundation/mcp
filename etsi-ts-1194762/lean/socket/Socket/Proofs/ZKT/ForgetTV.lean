-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.ForgetHit

/-!
# P3.14 (S3′_T) One real attempt against one forgetting attempt

**`real_forget_tvT`**: from a cache with `k` points, a real attempt of a `μ`-round prover and a
forgetting one, each followed by the remaining `n` real attempts and a continuation with at most
`R` queries, are within `k·Σ_r β_r + [an abort is possible]·(n·μ + R)·Σ_r β_r`. With the bad
flag on both sides (`augR`, `augF`): the real attempt agrees with the fresh one off the bad event
(`attemptK_agree`), and the bad event has probability at most `k·Σ_r β_r` on both
(`attemptK_bad_eq`, `attemptK_fresh_bad`), so `tv_split` leaves the fresh attempt with `augM`
against the forgetting one: `aug_tv` for each outcome, `hit_le` over the attempt.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]
variable {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
  (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof) (hin : (r : Fin μ) → Stmt → Pre r → H)
  (s : Stmt) (w : Wit)

omit [DecidableEq H] [SampleableType Chal] in
open Classical in
/-- The bad flag is set with at most the probability of the bad event. -/
theorem aug_fst_le (σ : Cache H Chal)
    (mq : ProbComp (Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal))
    (K : Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal → ProbComp Bool) :
    Pr{let x ← mq >>= fun q => (fun b => (decide (badT hin s σ q), b)) <$> K q}[x.1 = true] ≤
      Pr{let q ← mq}[badT hin s σ q] := by
  refine (prEvent_bind_le_prEvent_mul_of_forall_le mq _ (fun q => badT hin s σ q) _ (ε := 1)
    (fun _ _ => prEvent_le_one _) fun q hq => ?_).trans (le_of_eq (mul_one _))
  rw [prEvent_map]
  exact prEvent_eq_zero_of_forall_not _ _ fun b hb => hq (by simpa using hb)

open Classical in
/-- **One real attempt against one forgetting attempt.** -/
theorem real_forget_tvT (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (n R : ℕ)
    (hG : ∀ r, IsQueryBoundP (G r) (· matches .inr _) R)
    (hinj : Function.Injective (fun p : (r : Fin μ) × Pre r => hin p.1 s p.2))
    {β : Fin μ → ℝ≥0∞} (hrp : ∀ c r x, Pr{let y ← rp.attemptAt s w c}[y.1 r = x] ≤ β r)
    (σ : Cache H Chal) (k : ℕ) (hσ : CacheSize σ k) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist (eRealT rp hin s w G (n + 1) σ) (eFT rp hin s w G n σ) ≤
      k * ∑ r, β r + (if CanAbortT rp s w then ((n * μ + R : ℕ) : ℝ≥0∞) else 0) * ∑ r, β r := by
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Bool × Bool) := ⊤
  let : MeasurableSpace (Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) := ⊤
  let : MeasurableSpace (((r : Fin μ) → Pre r) × Option Resp) := ⊤
  let : MeasurableSpace (Fin μ → Chal) := ⊤
  have hinj' := injective_round hin s hinj
  have e1 : eRealT rp hin s w G (n + 1) σ = Prod.snd <$>
      (attemptK rp s σ (roSource hin s) w >>= augR rp hin s w G n σ) := by
    rw [eRealT_succ, map_bind]
    simp only [augR, Functor.map_map, id_map']
  have e2 : eFT rp hin s w G n σ =ᵈ Prod.snd <$>
      (attemptK rp s σ (freshSrc fun r => hin r s) w >>= augF rp hin s w G n σ) := by
    refine (eFT_eq rp hin s w G n σ).trans ?_
    simp only [augF, map_bind, Functor.map_map, id_map']
    exact EvalDistEq.rfl
  rw [e1, measureETVDist_congr EvalDistEq.rfl e2]
  refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ?_
  refine (tv_split _ _ (attemptK rp s σ (freshSrc fun r => hin r s) w >>= augM rp hin s w G n σ)
    _ (fun x => x.1 = true) (k * ∑ r, β r) (fun p => ?_) (fun p => rfl)
    ((aug_fst_le hin s σ _ (contR rp hin s w G n)).trans
      ((attemptK_bad_eq rp hin s σ w hinj).trans_le
        (attemptK_fresh_bad rp hin s σ w hinj' hrp hσ)))
    ((aug_fst_le hin s σ _ (contFq rp hin s w G n σ)).trans
      (attemptK_fresh_bad rp hin s σ w hinj' hrp hσ))).trans ?_
  · -- off the bad event, the real attempt is the fresh one
    rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_congr fun q => ?_
    by_cases hq : badT hin s σ q
    · have h0 : ∀ K : ProbComp Bool, Pr{let x ← (fun b => (decide (badT hin s σ q), b)) <$> K}[
          p x ∧ ¬ x.1 = true] = 0 := fun K => by
        rw [prEvent_map]
        exact prEvent_eq_zero_of_forall_not _ _ fun b hb => hb.2 (by simpa using hq)
      rw [augM, ite_eq_left hq]
      unfold augF
      rw [h0, h0, mul_zero, mul_zero]
    · have hpt : Pr{let y ← attemptK rp s σ (roSource hin s) w}[y = q] =
          Pr{let y ← attemptK rp s σ (freshSrc fun r => hin r s) w}[y = q] := by
        have h := attemptK_agree rp hin s σ w hinj (fun y => y = q)
        have e : ∀ m : ProbComp (Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp ×
            Cache H Chal), Pr{let y ← m}[y = q ∧ ¬ badT hin s σ y] = Pr{let y ← m}[y = q] :=
          fun m => prEvent_congr _ _ _ fun y => ⟨fun h => h.1, fun h => ⟨h, h ▸ hq⟩⟩
        rwa [e, e] at h
      rw [augM, ite_eq_right hq, hpt]
      rfl
  · -- the fresh attempt: a later hit after an abort
    rw [add_comm]
    refine add_le_add le_rfl ?_
    rw [measureETVDist_congr (EvalDistEq.bind_left (attemptK_fresh_eq rp hin s σ w) _)
      (EvalDistEq.bind_left (attemptK_fresh_eq rp hin s σ w) _)]
    simp only [bind_assoc, bind_map_left]
    refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
      Measurable.of_discrete (fun _ => (if CanAbortT rp s w then ((n * μ + R : ℕ) : ℝ≥0∞) else 0) *
        ∑ r, β r) (ae_of_all _ fun c => ?_)).trans ?_
    · refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
        Measurable.of_discrete _ (ae_of_all _ fun a => aug_tv rp hin s w G n hinj σ c a)).trans ?_
      by_cases hA : CanAbortT rp s w
      · rw [ite_eq_left hA]
        have hGG : IsQueryBoundP (rp.fsRun hin s w n >>= G) (· matches .inr _) (n * μ + R) :=
          isQueryBoundP_bind (isQueryBoundP_fsRunT rp hin s w n) fun r _ => hG r
        refine le_trans (lintegral_mono fun a => ?_)
          (hit_le rp hin s w _ (n * μ + R) hGG σ hinj' hrp c)
        split_ifs
        · exact zero_le
        · rcases a with ⟨xs, _ | z⟩
          · exact le_rfl
          · exact zero_le
      · rw [ite_eq_right hA, zero_mul]
        refine le_of_eq ((lintegral_eq_zero_iff Measurable.of_discrete).2
          (ae_evalDist_of_forall_mem_support _ fun a ha => ?_))
        simp only [Pi.zero_apply]
        split_ifs
        · rfl
        · rcases a with ⟨xs, _ | z⟩
          · exact absurd ⟨c, _, ha, rfl⟩ hA
          · rfl
    · rw [lintegral_const]
      exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

end Socket

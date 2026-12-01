-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree.StatFresh
import Socket.Proofs.Priv.Stat

/-!
# P3.7 `privOfChallengeTree`, the statistical half: one attempt

One attempt of the `μ`-round Fiat–Shamir prover from cache `σ` (`attemptK`: the rounds against a
witness-free source of challenges, then the response), against the lazily sampled oracle
(`roSource`) or with fresh uniform challenges (`freshSrc`). The bad event `badT`: some round's
hash input was cached in `σ`.
* `attemptK_agree`: off the bad event, the two attempts agree (`adapt_ro_fresh_eq`, jointly
  injective round inputs); so the bad event has the same probability in both (`attemptK_bad_eq`);
* `attemptK_fresh_eq`: the fresh attempt draws the challenge vector first (`adapt_fresh_eq`);
* `attemptK_fresh_bad`: with at most `m` cached points, the bad event has probability at most
  `m·Σ_r β_r` (`RoundPredictable β`, a union bound over the rounds and the cached points);
* `attemptK_fresh_tv`: the fresh attempts of two witnesses are within `δ`
  (`WIPerChallengeStatT δ`);
* **`attemptK_tv`**: the attempts of two witnesses are within `δ + m·Σ_r β_r` (`tv_split`).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

omit [SampleableType Chal] in
/-- A cached hash input of an unpredictable value is unlikely. -/
theorem cached_le {α X : Type} (σ : Cache H Chal) (mx : ProbComp α) (f : α → X) (g : X → H)
    (hg : Function.Injective g) {β : ℝ≥0∞} (hb : ∀ x₀, Pr{let a ← mx}[f a = x₀] ≤ β) {m : ℕ}
    (hσ : CacheSize σ m) : Pr{let a ← mx}[(σ (g (f a))).isSome = true] ≤ m * β := by
  obtain ⟨l, hl, hmem⟩ := hσ
  calc _ ≤ Pr{let a ← mx}[∃ h ∈ l.toFinset, g (f a) = h] :=
        prEvent_mono _ _ _ fun a ha => ⟨_, List.mem_toFinset.mpr (hmem _ ha), rfl⟩
    _ ≤ ∑ h ∈ l.toFinset, Pr{let a ← mx}[g (f a) = h] := prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _h ∈ l.toFinset, β := Finset.sum_le_sum fun h _ => by
        by_cases hex : ∃ x₀, g x₀ = h
        · obtain ⟨x₀, rfl⟩ := hex
          exact (prEvent_mono _ _ _ fun a ha => hg ha).trans (hb x₀)
        · push Not at hex
          exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun a => hex (f a)) zero_le
    _ ≤ m * β := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (List.toFinset_card_le l).trans hl

variable {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
  (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof) (hin : (r : Fin μ) → Stmt → Pre r → H)
  (s : Stmt) (σ : Cache H Chal)

/-- One attempt from cache `σ` with the source `K`: the transcript, the response, the cache. -/
def attemptK (K : (r : Fin μ) → Pre r → Cache H Chal → ProbComp (Chal × Cache H Chal)) (w : Wit) :
    ProbComp (Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) :=
  ((fun st => ((), st)) <$> rp.init s w) >>= fun d =>
    (adaptRounds (fun r => rp.msg r s w) rp.recv K).run (d.2, σ) >>= fun p =>
      rp.resp s w p.2.1 >>= fun z => pure (d.1, p.1, z, p.2.2)

/-- Some round's hash input was cached at the start. -/
def badT (q : Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) : Prop :=
  ∃ r, (σ (hin r s (q.2.1 r).1)).isSome = true

/-- Off the bad event, the attempt against the oracle is the fresh one. -/
theorem attemptK_agree (w : Wit)
    (hinj : Function.Injective (fun p : (r : Fin μ) × Pre r => hin p.1 s p.2))
    (p : Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal → Prop) :
    Pr{let q ← attemptK rp s σ (roSource hin s) w}[p q ∧ ¬ badT hin s σ q] =
      Pr{let q ← attemptK rp s σ (freshSrc fun r => hin r s) w}[p q ∧ ¬ badT hin s σ q] := by
  unfold attemptK
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun d => ?_
  congr 1
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun y => ?_
  by_cases hy : ∀ r, σ (hin r s (y.1 r).1) = none
  · rw [show roSource hin s = roSrc (fun r => hin r s) from rfl,
      adapt_ro_fresh_eq _ _ (fun r => hin r s) hinj _ _ y hy]
  · have h0 : Pr{let q ← rp.resp s w y.2.1 >>= fun z => pure (d.1, y.1, z, y.2.2)}[
        p q ∧ ¬ badT hin s σ q] = 0 := by
      refine (prEvent_eq_zero_iff _ _).2 fun q hq hpq => hpq.2 ?_
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq
      obtain ⟨z, -, rfl⟩ := hq
      push Not at hy
      obtain ⟨r, hr⟩ := hy
      exact ⟨r, Option.isSome_iff_ne_none.2 hr⟩
    rw [h0, mul_zero, mul_zero]

/-- The bad event has the same probability against the oracle and with fresh challenges. -/
theorem attemptK_bad_eq (w : Wit)
    (hinj : Function.Injective (fun p : (r : Fin μ) × Pre r => hin p.1 s p.2)) :
    Pr{let q ← attemptK rp s σ (roSource hin s) w}[badT hin s σ q] =
      Pr{let q ← attemptK rp s σ (freshSrc fun r => hin r s) w}[badT hin s σ q] := by
  have h := attemptK_agree rp hin s σ w hinj fun _ => True
  simp only [true_and] at h
  rw [prEvent_not_eq_one_sub, prEvent_not_eq_one_sub] at h
  calc _ = 1 - (1 - Pr{let q ← attemptK rp s σ (roSource hin s) w}[badT hin s σ q]) :=
        (ENNReal.sub_sub_cancel ENNReal.one_ne_top (prEvent_le_one _)).symm
    _ = _ := by rw [h, ENNReal.sub_sub_cancel ENNReal.one_ne_top (prEvent_le_one _)]

/-- **The fresh attempt draws the challenge vector first.** -/
theorem attemptK_fresh_eq (w : Wit) :
    attemptK rp s σ (freshSrc fun r => hin r s) w =ᵈ (($ᵗ (Fin μ → Chal)) >>= fun c =>
      (fun a => ((), (fun r => (a.1 r, c r)), a.2, updAll (fun r => hin r s) σ a.1 c)) <$>
        rp.attemptAt s w c) := by
  unfold attemptK
  refine (EvalDistEq.bind_right _ fun (d : Unit × rp.St) =>
    EvalDistEq.bind_left (adapt_fresh_eq _ _ (fun r => hin r s) d.2 σ) _).trans ?_
  simp only [bind_map_left, bind_assoc]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun c => ?_)
  have e : (rp.init s w >>= fun st =>
      (fixRounds (fun r => rp.msg r s w) rp.recv c).run st >>= fun a => rp.resp s w a.2 >>=
        fun z => pure ((), (fun r => (a.1 r, c r)), z, updAll (fun r => hin r s) σ a.1 c)) =
      (fun a => ((), (fun r => (a.1 r, c r)), a.2, updAll (fun r => hin r s) σ a.1 c)) <$>
        rp.attemptAt s w c := by
    simp only [RoundProver.attemptAt, fixRounds, map_bind, map_pure]
  rw [← e]

/-- With fresh challenges, a cached round input is unlikely: at most `m·Σ_r β_r`. -/
theorem attemptK_fresh_bad (w : Wit) (hinj : ∀ r, Function.Injective (hin r s))
    {β : Fin μ → ℝ≥0∞} (hrp : ∀ c r x, Pr{let y ← rp.attemptAt s w c}[y.1 r = x] ≤ β r) {m : ℕ}
    (hσ : CacheSize σ m) :
    Pr{let q ← attemptK rp s σ (freshSrc fun r => hin r s) w}[badT hin s σ q] ≤
      m * ∑ r, β r := by
  rw [(attemptK_fresh_eq rp hin s σ w).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun c => ?_
  rw [prEvent_map]
  calc _ ≤ Pr{let a ← rp.attemptAt s w c}[∃ r ∈ Finset.univ, (σ (hin r s (a.1 r))).isSome = true] :=
        prEvent_mono _ _ _ fun a ⟨r, hr⟩ => ⟨r, Finset.mem_univ _, hr⟩
    _ ≤ ∑ r, Pr{let a ← rp.attemptAt s w c}[(σ (hin r s (a.1 r))).isSome = true] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ ∑ r, m * β r := Finset.sum_le_sum fun r _ =>
        cached_le σ _ (fun a : ((r : Fin μ) → Pre r) × Option Resp => a.1 r) (hin r s) (hinj r) (hrp c r) hσ
    _ = m * ∑ r, β r := (Finset.mul_sum _ _ _).symm

/-- With fresh challenges, two witnesses are within `δ`. -/
theorem attemptK_fresh_tv (w w' : Wit) {δ : ℝ≥0∞}
    (hwi : ∀ c, letI : MeasurableSpace (((r : Fin μ) → Pre r) × Option Resp) := ⊤
      measureETVDist (rp.attemptAt s w c) (rp.attemptAt s w' c) ≤ δ) :
    letI : MeasurableSpace (Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) :=
      ⊤
    measureETVDist (attemptK rp s σ (freshSrc fun r => hin r s) w)
      (attemptK rp s σ (freshSrc fun r => hin r s) w') ≤ δ := by
  let : MeasurableSpace (Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) := ⊤
  let : MeasurableSpace (((r : Fin μ) → Pre r) × Option Resp) := ⊤
  let : MeasurableSpace (Fin μ → Chal) := ⊤
  rw [measureETVDist_congr (attemptK_fresh_eq rp hin s σ w) (attemptK_fresh_eq rp hin s σ w')]
  calc _ ≤ ∫⁻ _c, δ ∂𝒟[$ᵗ (Fin μ → Chal)] :=
        measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete _
          (ae_of_all _ fun c => (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (hwi c))
    _ = δ * 𝒟[$ᵗ (Fin μ → Chal)] Set.univ := lintegral_const δ
    _ ≤ δ := mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

omit [DecidableEq H] [SampleableType Chal] in
/-- Jointly injective round inputs are injective in each round. -/
theorem injective_round (hinj : Function.Injective (fun p : (r : Fin μ) × Pre r => hin p.1 s p.2))
    (r : Fin μ) : Function.Injective (hin r s) := fun x x' h => by
  have := hinj (a₁ := ⟨r, x⟩) (a₂ := ⟨r, x'⟩) h
  simpa using this

/-- **One attempt**: from a cache with at most `m` points, within `δ + m·Σ_r β_r`. -/
theorem attemptK_tv (w w' : Wit)
    (hinj : Function.Injective (fun p : (r : Fin μ) × Pre r => hin p.1 s p.2)) {δ : ℝ≥0∞}
    {β : Fin μ → ℝ≥0∞}
    (hwi : ∀ c, letI : MeasurableSpace (((r : Fin μ) → Pre r) × Option Resp) := ⊤
      measureETVDist (rp.attemptAt s w c) (rp.attemptAt s w' c) ≤ δ)
    (hrp : ∀ c r x, Pr{let y ← rp.attemptAt s w c}[y.1 r = x] ≤ β r)
    (hrp' : ∀ c r x, Pr{let y ← rp.attemptAt s w' c}[y.1 r = x] ≤ β r) {m : ℕ}
    (hσ : CacheSize σ m) :
    letI : MeasurableSpace (Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) :=
      ⊤
    measureETVDist (attemptK rp s σ (roSource hin s) w) (attemptK rp s σ (roSource hin s) w') ≤
      δ + m * ∑ r, β r :=
  (tv_split _ _ _ _ (badT hin s σ) _ (attemptK_agree rp hin s σ w hinj)
    (attemptK_agree rp hin s σ w' hinj)
    ((attemptK_bad_eq rp hin s σ w hinj).trans_le
      (attemptK_fresh_bad rp hin s σ w (injective_round hin s hinj) hrp hσ))
    ((attemptK_bad_eq rp hin s σ w' hinj).trans_le
      (attemptK_fresh_bad rp hin s σ w' (injective_round hin s hinj) hrp' hσ))).trans
    (add_le_add_left (attemptK_fresh_tv rp hin s σ w w' hwi) _)

end Socket

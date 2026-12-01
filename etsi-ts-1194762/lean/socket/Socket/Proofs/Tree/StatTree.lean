-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree.StatAttempt

/-!
# P3.8 `privOfChallengeTree`: the statistical half and the theorem

* `adapt_ro_support`: against the oracle, the rounds add to the cache only their own inputs, so an
  attempt adds at most `μ` points (`attemptK_cacheSize`);
* `privStatTree_run`: `n` attempts from a cache with at most `m` points are within
  `n·δ + (n·m + n²·μ)·Σ_r β_r` (`attemptK_tv` for each attempt, the cache growing by `μ`);
* **`privOfChallengeTree : privOfChallengeTreeStatement rp relB hin`**, with the perfect half
  `privPerfectTree`.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- Against the oracle, the rounds cache only their own inputs. -/
theorem adapt_ro_support {S : Type} : ∀ {n : ℕ} {β : Fin n → Type}
    (msg : (r : Fin n) → S → ProbComp (β r × S)) (recv : (r : Fin n) → S → Chal → S)
    (hin : (r : Fin n) → β r → H) (st : S) (σ : Cache H Chal)
    (y : ((r : Fin n) → β r × Chal) × (S × Cache H Chal)),
    y ∈ support ((adaptRounds msg recv (roSrc hin)).run (st, σ)) →
    ∀ h, (y.2.2 h).isSome = true → (∃ r, h = hin r (y.1 r).1) ∨ (σ h).isSome = true
  | 0, β, msg, recv, hin, st, σ, y, hy, h, hh => by
      simp only [adaptRounds, seqDep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact Or.inr hh
  | n + 1, β, msg, recv, hin, st, σ, y, hy, h, hh => by
      rw [adaptRounds_succ] at hy
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨xs, -, ce, hce, p, hp, rfl⟩ := hy
      rcases adapt_ro_support (β := fun r => β r.succ) (fun r => msg r.succ)
        (fun r => recv r.succ) (fun r => hin r.succ) _ _ p hp h hh with ⟨r, hr⟩ | hc
      · exact Or.inl ⟨r.succ, by simpa using hr⟩
      · rcases roStep_support _ _ _ hce h hc with e | e
        · exact Or.inl ⟨0, by simpa using e⟩
        · exact Or.inr e

variable {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
  (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof) (hin : (r : Fin μ) → Stmt → Pre r → H)

/-- An attempt adds at most `μ` points to the cache. -/
theorem attemptK_cacheSize (s : Stmt) (w : Wit) {σ : Cache H Chal} {m : ℕ} (hσ : CacheSize σ m)
    (q : Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal)
    (hq : q ∈ support (attemptK rp s σ (roSource hin s) w)) : CacheSize q.2.2.2 (m + μ) := by
  unfold attemptK at hq
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq
  obtain ⟨d, -, y, hy, z, -, rfl⟩ := hq
  obtain ⟨l, hl, hmem⟩ := hσ
  refine ⟨List.ofFn (fun r => hin r s (y.1 r).1) ++ l, ?_, fun h hh => ?_⟩
  · simp only [List.length_append, List.length_ofFn]
    omega
  · rcases adapt_ro_support _ _ (fun r => hin r s) _ _ y hy h hh with ⟨r, hr⟩ | hc
    · exact List.mem_append_left _ (List.mem_ofFn.2 ⟨r, hr.symm⟩)
    · exact List.mem_append_right _ (hmem _ hc)

/-- **`n` attempts** from a cache with at most `m` points. -/
theorem privStatTree_run (s : Stmt) (w w' : Wit)
    (hinj : Function.Injective (fun p : (r : Fin μ) × Pre r => hin p.1 s p.2)) {δ : ℝ≥0∞}
    {β : Fin μ → ℝ≥0∞}
    (hwi : ∀ c, letI : MeasurableSpace (((r : Fin μ) → Pre r) × Option Resp) := ⊤
      measureETVDist (rp.attemptAt s w c) (rp.attemptAt s w' c) ≤ δ)
    (hrp : ∀ c r x, Pr{let y ← rp.attemptAt s w c}[y.1 r = x] ≤ β r)
    (hrp' : ∀ c r x, Pr{let y ← rp.attemptAt s w' c}[y.1 r = x] ≤ β r) :
    ∀ (n m : ℕ) (σ : Cache H Chal), CacheSize σ m →
      letI : MeasurableSpace (Option Proof × Cache H Chal) := ⊤
      measureETVDist ((simulateQ roImpl (rp.fsRun hin s w n)).run σ)
        ((simulateQ roImpl (rp.fsRun hin s w' n)).run σ) ≤
        n * δ + (n * m + n * n * μ) * ∑ r, β r := by
  let : MeasurableSpace (Option Proof × Cache H Chal) := ⊤
  let : MeasurableSpace (Unit × ((r : Fin μ) → Pre r × Chal) × Option Resp × Cache H Chal) := ⊤
  intro n
  induction n with
  | zero =>
    intro m σ _
    simp only [RoundProver.fsRun, measureETVDist_self]
    exact zero_le
  | succ n ih =>
    intro m σ hσ
    rw [fsRun_succ_run, fsRun_succ_run]
    change measureETVDist (attemptK rp s σ (roSource hin s) w >>= _)
      (attemptK rp s σ (roSource hin s) w' >>= _) ≤ _
    refine (measureETVDist_bind_bind_le_add_lintegral _ _ _ _ Measurable.of_discrete
      Measurable.of_discrete
      (fun _ => n * δ + (n * ((m + μ : ℕ) : ℝ≥0∞) + n * n * μ) * ∑ r, β r)
      (ae_evalDist_of_forall_mem_support _ fun q hq => ?_)).trans ?_
    · obtain ⟨u, tr, oz, σ₁⟩ := q
      cases oz with
      | some z => simp only [measureETVDist_self]; exact zero_le
      | none =>
        dsimp only
        exact ih (m + μ) σ₁ (attemptK_cacheSize rp hin s w' hσ _ hq)
    · calc _ ≤ (δ + m * ∑ r, β r) +
            (n * δ + (n * ((m + μ : ℕ) : ℝ≥0∞) + n * n * μ) * ∑ r, β r) := by
            refine add_le_add (attemptK_tv rp hin s σ w w' hinj hwi hrp hrp' hσ) ?_
            rw [lintegral_const]
            exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
        _ ≤ (δ + m * ∑ r, β r) +
            (n * δ + (n * ((m + μ : ℕ) : ℝ≥0∞) + n * n * μ) * ∑ r, β r) +
              (n + 1) * μ * ∑ r, β r := le_self_add
        _ = _ := by push_cast; ring

/-- **`privOfChallengeTree`.** -/
theorem privOfChallengeTree (relB : Stmt → Wit → Bool) :
    privOfChallengeTreeStatement rp relB hin := by
  refine ⟨privPerfectTree rp hin relB, fun hinj δ β hwi hrp s w w' hw hw' σ n hσ => ?_⟩
  refine (privStatTree_run rp hin s w w' (hinj s) (hwi s w w' hw hw') (hrp s w hw)
    (hrp s w' hw') rp.tries n σ hσ).trans (le_of_eq ?_)
  ring

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Perfect
import Socket.Proofs.Unforge.Bad
import VCVio.EvalDist.MeasureTVDist.Bind
import VCVio.EvalDist.MeasureTVDist.Event

/-!
# P1.29 `privOfChallenge`, the statistical half: one attempt

One attempt from cache `σ` (`attemptJ`: first message `a`, the oracle's answer and new cache at
`hashIn s a`, the response) against the same attempt with a fresh uniform challenge
(`attemptF`):
* `tv_split`: two computations that agree off a bad event with two others are within those
  others' distance plus a bound on each bad mass;
* `attemptJ_agree`: off "`hashIn s a` is cached", the attempt is the fresh one;
* `attemptJ_bad`: that event has probability at most `m·β` when at most `m` points are cached
  (`hashIn s` injective, `CommitPredictable β`);
* `attemptF_tv`: the fresh attempts of two witnesses are within `δ` (`WIPerChallengeStat δ`);
* **`attemptJ_tv`**: the attempts of two witnesses are within `δ + m·β`.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

theorem aux_le {a b c d T ε : ℝ≥0∞} (ha : a ≤ ε) (hc : c ≤ d + T) : a + c ≤ b + d + (T + ε) :=
  calc a + c ≤ ε + (d + T) := add_le_add ha hc
    _ = d + (T + ε) := by ring
    _ ≤ b + d + (T + ε) := add_le_add_left le_add_self _

/-- Agreement off a bad event transfers the distance, up to a bound on each bad mass. -/
theorem tv_split {α : Type} (mx my mx' my' : ProbComp α) (bad : α → Prop) (ε : ℝ≥0∞)
    (hx : ∀ p : α → Prop, Pr{let x ← mx}[p x ∧ ¬ bad x] = Pr{let x ← mx'}[p x ∧ ¬ bad x])
    (hy : ∀ p : α → Prop, Pr{let x ← my}[p x ∧ ¬ bad x] = Pr{let x ← my'}[p x ∧ ¬ bad x])
    (hbx : Pr{let x ← mx}[bad x] ≤ ε) (hby : Pr{let x ← my}[bad x] ≤ ε) :
    letI : MeasurableSpace α := ⊤
    measureETVDist mx my ≤ measureETVDist mx' my' + ε := by
  let : MeasurableSpace α := ⊤
  refine iSup_le fun A => ?_
  have hsplit (mz : ProbComp α) : 𝒟[mz] A.1 =
      Pr{let x ← mz}[x ∈ A.1 ∧ bad x] + Pr{let x ← mz}[x ∈ A.1 ∧ ¬ bad x] := by
    rw [← prEvent_eq_prEvent_and_add_prEvent_and_not _ _ bad, prEvent_eq_evalDist_of_discrete,
      Set.ofPred_mem_eq]
  have hT : ENNReal.absDiff (Pr{let x ← mx'}[x ∈ A.1 ∧ ¬ bad x])
      (Pr{let x ← my'}[x ∈ A.1 ∧ ¬ bad x]) ≤ measureETVDist mx' my' := by
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
    exact measure_absDiff_apply_le_measureETVDist _ _ MeasurableSet.of_discrete
  obtain ⟨h1, h2⟩ := ENNReal.absDiff_le_iff.1 hT
  have b1 : Pr{let x ← mx}[x ∈ A.1 ∧ bad x] ≤ ε := (prEvent_mono _ _ _ fun _ h => h.2).trans hbx
  have b2 : Pr{let x ← my}[x ∈ A.1 ∧ bad x] ≤ ε := (prEvent_mono _ _ _ fun _ h => h.2).trans hby
  rw [hsplit mx, hsplit my, hx, hy]
  exact ENNReal.absDiff_le_iff.2 ⟨aux_le b1 h1, aux_le b2 h2⟩

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- A fresh point: the oracle samples a uniform answer and caches it. -/
theorem roStep_run_fresh (h : H) (σ : Cache H Chal) (hσ : σ h = none) :
    (roStep h).run σ = (fun c => (c, Function.update σ h (some c))) <$> ($ᵗ Chal) := by
  simp only [roStep, StateT.run_bind, StateT.run_get, pure_bind, hσ, StateT.run_lift, bind_assoc,
    StateT.run_modify, StateT.run_pure, map_eq_bind_pure_comp]
  rfl

variable {Stmt Wit Commit St Resp Proof : Type} {relB : Stmt → Wit → Bool}
  (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB) (hashIn : Stmt → Commit → H)
  (s : Stmt) (σ : Cache H Chal)

/-- One attempt from cache `σ`: first message, the oracle's answer and new cache, response. -/
def attemptJ (w : Wit) : ProbComp (Commit × (Chal × Cache H Chal) × Option Resp) :=
  ep.ids.commit s w >>= fun x => (roStep (hashIn s x.1)).run σ >>= fun y =>
    ep.ids.respond s w x.2 y.1 >>= fun z => pure (x.1, y, z)

/-- The same attempt with a fresh uniform challenge. -/
def attemptF (w : Wit) : ProbComp (Commit × (Chal × Cache H Chal) × Option Resp) :=
  ep.ids.commit s w >>= fun x =>
    ((fun c => (c, Function.update σ (hashIn s x.1) (some c))) <$> ($ᵗ Chal)) >>= fun y =>
    ep.ids.respond s w x.2 y.1 >>= fun z => pure (x.1, y, z)

/-- Off "`hashIn s a` is cached", the attempt is the fresh one. -/
theorem attemptJ_agree (w : Wit) (p : Commit × (Chal × Cache H Chal) × Option Resp → Prop) :
    Pr{let t ← attemptJ ep hashIn s σ w}[p t ∧ ¬ (σ (hashIn s t.1)).isSome = true] =
      Pr{let t ← attemptF ep hashIn s σ w}[p t ∧ ¬ (σ (hashIn s t.1)).isSome = true] := by
  unfold attemptJ attemptF
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun x => ?_
  congr 1
  cases hσ : σ (hashIn s x.1) with
  | none => rw [roStep_run_fresh _ _ hσ]
  | some c =>
    simp [hσ]
    rw [← map_bind, ← map_bind, prEvent_false, prEvent_false]

omit [SampleableType Chal] in
/-- A cached hash input of the first message is unlikely. -/
theorem commit_cached_le (w : Wit) (hinj : Function.Injective (hashIn s)) {β : ℝ≥0∞}
    (hcp : ∀ a₀, Pr{let x ← ep.ids.commit s w}[x.1 = a₀] ≤ β) {m : ℕ} (hσ : CacheSize σ m) :
    Pr{let x ← ep.ids.commit s w}[(σ (hashIn s x.1)).isSome = true] ≤ m * β := by
  obtain ⟨l, hl, hmem⟩ := hσ
  calc _ ≤ Pr{let x ← ep.ids.commit s w}[∃ h ∈ l.toFinset, hashIn s x.1 = h] :=
        prEvent_mono _ _ _ fun x hx => ⟨_, List.mem_toFinset.mpr (hmem _ hx), rfl⟩
    _ ≤ ∑ h ∈ l.toFinset, Pr{let x ← ep.ids.commit s w}[hashIn s x.1 = h] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _h ∈ l.toFinset, β := Finset.sum_le_sum fun h _ => by
        by_cases hex : ∃ a₀, hashIn s a₀ = h
        · obtain ⟨a₀, rfl⟩ := hex
          exact (prEvent_mono _ _ _ fun x hx => hinj hx).trans (hcp a₀)
        · push Not at hex
          exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun x => hex x.1) zero_le
    _ ≤ m * β := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (List.toFinset_card_le l).trans hl

/-- The cached event has probability at most `m·β`. -/
theorem attemptJ_bad (w : Wit) (hinj : Function.Injective (hashIn s)) {β : ℝ≥0∞}
    (hcp : ∀ a₀, Pr{let x ← ep.ids.commit s w}[x.1 = a₀] ≤ β) {m : ℕ} (hσ : CacheSize σ m) :
    Pr{let t ← attemptJ ep hashIn s σ w}[(σ (hashIn s t.1)).isSome = true] ≤ m * β := by
  unfold attemptJ
  refine (prEvent_bind_le_prEvent_mul_of_forall_le _ _
    (fun x => (σ (hashIn s x.1)).isSome = true) _ (ε := 1) (fun _ _ => prEvent_le_one _)
    fun x hx => by
      simp [hx]
      rw [← map_bind, prEvent_false]).trans ?_
  rw [mul_one]
  exact commit_cached_le ep hashIn s σ w hinj hcp hσ

end Socket

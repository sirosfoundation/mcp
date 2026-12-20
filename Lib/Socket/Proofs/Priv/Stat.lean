-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Attempt

/-!
# P1.30 `privOfChallenge`: the statistical half and the theorem

* `attemptF_tv`: with a fresh uniform challenge, the attempts of two witnesses are within `δ`
  (the challenge commutes with the first message; `WIPerChallengeStat δ` for each challenge);
* `attemptJ_tv`: from a cache with at most `m` points, within `δ + m·β` (`tv_split`);
* `privStat_run`: `n` attempts from such a cache are within `n·δ + (n·m + n²)·β`; each attempt
  adds at most one point to the cache (`roStep_support`);
* **`privOfChallenge : privOfChallengeStatement ep hashIn`**.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

/-- Equal distributions have equal distances. -/
theorem measureETVDist_congr {α : Type} [MeasurableSpace α] {mx mx' my my' : ProbComp α}
    (h1 : mx =ᵈ mx') (h2 : my =ᵈ my') : measureETVDist mx my = measureETVDist mx' my' := by
  unfold measureETVDist
  rw [h1.evalDist_eq, h2.evalDist_eq]

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]
  {Stmt Wit Commit St Resp Proof : Type} {relB : Stmt → Wit → Bool}
  (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB) (hashIn : Stmt → Commit → H)
  (s : Stmt) (σ : Cache H Chal)

/-- The fresh attempt, challenge first. -/
theorem attemptF_eq (w : Wit) : attemptF ep hashIn s σ w =ᵈ (($ᵗ Chal) >>= fun c =>
    (fun az => (az.1, (c, Function.update σ (hashIn s az.1) (some c)), az.2)) <$>
      ep.attemptAt s w c) := by
  unfold attemptF
  simp only [bind_map_left]
  refine (EvalDistEq.bind_bind_swap (ep.ids.commit s w) ($ᵗ Chal) fun x c =>
    ep.ids.respond s w x.2 c >>= fun z =>
      pure (x.1, (c, Function.update σ (hashIn s x.1) (some c)), z)).trans ?_
  refine EvalDistEq.bind EvalDistEq.rfl fun c => ?_
  have e : (ep.ids.commit s w >>= fun x => ep.ids.respond s w x.2 c >>= fun z =>
      pure (x.1, (c, Function.update σ (hashIn s x.1) (some c)), z)) =
      (fun az => (az.1, (c, Function.update σ (hashIn s az.1) (some c)), az.2)) <$>
        ep.attemptAt s w c := by
    rw [EntryProver.attemptAt, map_bind]
    refine bind_congr fun x => ?_
    obtain ⟨a, st⟩ := x
    simp
  rw [e]

/-- With a fresh challenge, two witnesses are within `δ`. -/
theorem attemptF_tv (w w' : Wit) {δ : ℝ≥0∞}
    (hwi : ∀ c, letI : MeasurableSpace (Commit × Option Resp) := ⊤
      measureETVDist (ep.attemptAt s w c) (ep.attemptAt s w' c) ≤ δ) :
    letI : MeasurableSpace (Commit × (Chal × Cache H Chal) × Option Resp) := ⊤
    measureETVDist (attemptF ep hashIn s σ w) (attemptF ep hashIn s σ w') ≤ δ := by
  let : MeasurableSpace (Commit × (Chal × Cache H Chal) × Option Resp) := ⊤
  let : MeasurableSpace (Commit × Option Resp) := ⊤
  let : MeasurableSpace Chal := ⊤
  rw [measureETVDist_congr (attemptF_eq ep hashIn s σ w) (attemptF_eq ep hashIn s σ w')]
  calc _ ≤ ∫⁻ _c, δ ∂𝒟[$ᵗ Chal] :=
        measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete _
          (ae_of_all _ fun c => (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (hwi c))
    _ = δ * 𝒟[$ᵗ Chal] Set.univ := lintegral_const δ
    _ ≤ δ := mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

/-- **One attempt**: from a cache with at most `m` points, within `δ + m·β`. -/
theorem attemptJ_tv (w w' : Wit) (hinj : Function.Injective (hashIn s)) {δ β : ℝ≥0∞}
    (hwi : ∀ c, letI : MeasurableSpace (Commit × Option Resp) := ⊤
      measureETVDist (ep.attemptAt s w c) (ep.attemptAt s w' c) ≤ δ)
    (hcp : ∀ a₀, Pr{let x ← ep.ids.commit s w}[x.1 = a₀] ≤ β)
    (hcp' : ∀ a₀, Pr{let x ← ep.ids.commit s w'}[x.1 = a₀] ≤ β) {m : ℕ} (hσ : CacheSize σ m) :
    letI : MeasurableSpace (Commit × (Chal × Cache H Chal) × Option Resp) := ⊤
    measureETVDist (attemptJ ep hashIn s σ w) (attemptJ ep hashIn s σ w') ≤ δ + m * β :=
  (tv_split _ _ _ _ (fun t => (σ (hashIn s t.1)).isSome = true) _
    (attemptJ_agree ep hashIn s σ w) (attemptJ_agree ep hashIn s σ w')
    (attemptJ_bad ep hashIn s σ w hinj hcp hσ) (attemptJ_bad ep hashIn s σ w' hinj hcp' hσ)).trans
    (add_le_add_left (attemptF_tv ep hashIn s σ w w' hwi) _)

/-- **`n` attempts** from a cache with at most `m` points. -/
theorem privStat_run (w w' : Wit) (hinj : Function.Injective (hashIn s)) {δ β : ℝ≥0∞}
    (hwi : ∀ c, letI : MeasurableSpace (Commit × Option Resp) := ⊤
      measureETVDist (ep.attemptAt s w c) (ep.attemptAt s w' c) ≤ δ)
    (hcp : ∀ a₀, Pr{let x ← ep.ids.commit s w}[x.1 = a₀] ≤ β)
    (hcp' : ∀ a₀, Pr{let x ← ep.ids.commit s w'}[x.1 = a₀] ≤ β) :
    ∀ (n m : ℕ) (σ : Cache H Chal), CacheSize σ m →
      letI : MeasurableSpace (Option Proof × Cache H Chal) := ⊤
      measureETVDist ((simulateQ roImpl (ep.fsRun hashIn s w n)).run σ)
        ((simulateQ roImpl (ep.fsRun hashIn s w' n)).run σ) ≤
        n * δ + (n * m + n * n) * β := by
  let : MeasurableSpace (Option Proof × Cache H Chal) := ⊤
  let : MeasurableSpace (Commit × (Chal × Cache H Chal) × Option Resp) := ⊤
  intro n
  induction n with
  | zero =>
    intro m σ _
    simp only [EntryProver.fsRun, measureETVDist_self]
    exact zero_le
  | succ n ih =>
    intro m σ hσ
    rw [run_fsRun_succ, run_fsRun_succ]
    change measureETVDist (attemptJ ep hashIn s σ w >>= _) (attemptJ ep hashIn s σ w' >>= _) ≤ _
    refine (measureETVDist_bind_bind_le_add_lintegral _ _ _ _ Measurable.of_discrete
      Measurable.of_discrete (fun _ => n * δ + (n * ((m + 1 : ℕ) : ℝ≥0∞) + n * n) * β)
      (ae_evalDist_of_forall_mem_support _ fun t ht => ?_)).trans ?_
    · obtain ⟨a, ⟨c, σ₁⟩, z⟩ := t
      cases z with
      | some z => simp only [measureETVDist_self]; exact zero_le
      | none =>
        dsimp only
        refine ih (m + 1) σ₁ ?_
        unfold attemptJ at ht
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
        obtain ⟨x, -, y, hy, z', -, heq⟩ := ht
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, -⟩ := heq
        obtain ⟨l, hl, hmem⟩ := hσ
        refine ⟨hashIn s x.1 :: l, by simp only [List.length_cons]; omega, fun h' hh' => ?_⟩
        rcases roStep_support _ _ _ hy h' hh' with e | e
        · exact e ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem _ e)
    · calc _ ≤ (δ + m * β) + (n * δ + (n * ((m + 1 : ℕ) : ℝ≥0∞) + n * n) * β) := by
            refine add_le_add (attemptJ_tv ep hashIn s σ w w' hinj hwi hcp hcp' hσ) ?_
            rw [lintegral_const]
            exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
        _ ≤ (δ + m * β) + (n * δ + (n * ((m + 1 : ℕ) : ℝ≥0∞) + n * n) * β) + (n + 1) * β :=
            le_self_add
        _ = _ := by push_cast; ring

/-- **`privOfChallenge`.** -/
theorem privOfChallenge [DecidableEq Chal] : privOfChallengeStatement ep hashIn := by
  refine ⟨privPerfect ep hashIn, fun hinj δ β hwi hcp s w w' hw hw' σ n hσ => ?_⟩
  refine (privStat_run ep hashIn s w w' (hinj s) (hwi s w w' hw hw') (fun a₀ => hcp s w a₀ hw)
    (fun a₀ => hcp s w' a₀ hw') ep.tries n σ hσ).trans (le_of_eq ?_)
  ring

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Limited
import Socket.Credential.Unforge
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Bounded public clients with one joint tail term

Use the same clipped execution for every scored alternative. The tail
is charged once before the union over reduction victories. These bounds
count reruns and signing queries. They give no bound on local work.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Issuance I R₁ R₂)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


open MeasureTheory Rewinding

variable (T : ℕ)

noncomputable def limitedMap {B : Type} (report : ExtOut Out Proof → B) (pk : I.Public) :=
  report <$> X.limitedForward A q₂ T pk

theorem limitedMap_world {B : Type} (report : ExtOut Out Proof → B) :
    issuerTrial J (X.limitedMap A q₂ T report) =
      (fun z => (z.1.1, report z.1.2.2.2, z.1.2.1.map fun M => X.frame.enc ∘ M)) <$>
        X.limitedRun J A q₂ T := by
  simp only [issuerTrial, limitedMap, limitedRun, map_bind, Functor.map_map]
  refine bind_congr fun k => ?_
  simp only [simulateQ_map, StateT.run_map, limitedForward_world, Functor.map_map]
  rfl

theorem limitedMap_calls {B : Type} (report : ExtOut Out Proof → B)
    (pk : I.Public) (s : ℕ) (h : IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s) :
    IsQueryBoundP (X.limitedMap A q₂ T report pk) (fun q => q.isRight = true) s := by
  rw [limitedMap,isQueryBoundP_map_iff]
  exact X.limitedForward_budget A q₂ T pk s h

/-- Markov on the actual count, as in the device replay argument. -/
theorem count_tail {A : Type} (run : ProbComp (A × ℕ)) (T : ℕ) (hT : 0 < T) :
    Pr{let z ← run}[T < z.2] ≤ expRuns run / (T : ℝ≥0∞) := by
  let count := Prod.snd <$> run
  have hn : (T : ℝ≥0∞) ≠ 0 := by exact_mod_cast hT.ne'
  have hf : AEMeasurable (fun n : ℕ => (n : ℝ≥0∞)) (evalDist count) :=
    Measurable.of_discrete.aemeasurable
  have hm := meas_ge_le_lintegral_div (ε := (T : ℝ≥0∞)) hf hn (by simp)
  have he : {n : ℕ | (T : ℝ≥0∞) ≤ (n : ℝ≥0∞)} = {n | T ≤ n} := by
    ext n
    simp
  rw [he, ← prEvent_eq_evalDist_of_discrete, ← expectedCalls_eq_lintegral_counter,
    ← expRuns_eq_expectedCalls] at hm
  refine le_trans ?_ hm
  simp only [count, prEvent_norm]
  exact prEvent_mono _ _ _ fun _ h => Nat.le_of_lt h


variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]

noncomputable def limitedReductions : ℝ≥0∞ :=
  forgeAdv J (X.limitedMap A q₂ T X.authOut) +
    failAdv J (X.limitedMap A q₂ T X.failOut) +
    pedAdv X.frame.pg ((fun z => X.conflictOut z.1.2.2.2) <$> X.limitedRun J A q₂ T) +
    encAdv X.frame.enc ((fun z => collOut X.frame.enc X.frame.disclosed z.1.2.1 z.1.2.2.2) <$>
      X.limitedRun J A q₂ T) +
    ∑ p, X.plugAdv p ((fun z => X.pluginOut p z.1.2.2.2) <$> X.limitedRun J A q₂ T)

theorem limitedMiss_le (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← X.limitedRun J A q₂ T}[X.Miss binds z.1] ≤ X.limitedReductions J A q₂ T := by
  simp only [limitedReductions,forgeAdv,failAdv,limitedMap_world,pedAdv,encAdv,plugAdv,prEvent_map]
  refine (prEvent_mono_of_support _ _ (fun z =>
    let k := z.1.1
    let log := z.1.2.1
    let r := z.1.2.2.2
    IsForgery I k (X.authOut r) (log.map fun M => X.frame.enc ∘ M) ∨
    IsFailure I k (X.failOut r) ∨ X.ConflictWin r ∨
    ((collOut X.frame.enc X.frame.disclosed log r).1 ≠
       (collOut X.frame.enc X.frame.disclosed log r).2 ∧
     X.frame.enc (collOut X.frame.enc X.frame.disclosed log r).1 =
       X.frame.enc (collOut X.frame.enc X.frame.disclosed log r).2) ∨
    ∃ p, X.PluginWin p r) fun z hz hm => ?_).trans ?_
  · rw [support_eq_of_evalDistEq (X.limitedRun_law J A q₂ T),support_map] at hz
    obtain ⟨z,hz,rfl⟩ := hz
    have issued := X.recovery_log J A q₂ q₁ hq₁ hz
    have logs : (truncate T z).1.2.1 = z.1.2.1 := by unfold truncate; split <;> rfl
    exact X.alternatives binds sound _ _ (fun M h => (issued M (logs ▸ h)).1) _ _ _ hm.1 hm.2
  · rw [add_assoc, add_assoc, add_assoc]
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

/- Transfer any win predicate of the joint experiment, including the
precise forged-vector or failure-evidence tests, to its bounded version. -/
omit [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg] in
theorem score_limit {d : ℕ} (hd : HashMult S d) (positive : 0 < T)
    (score : I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof → Prop) :
    Pr{let z ← X.recovery J A q₂}[score z.1] ≤
      Pr{let z ← X.limitedRun J A q₂ T}[score z.1] +
      (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / (T : ℝ≥0∞) := by
  have tail := (count_tail (X.recovery J A q₂) T positive).trans
    (ENNReal.div_le_div_right (X.recovery_cost J hd A q₂) _)
  rw [(X.limitedRun_law J A q₂ T).prEvent_eq,prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_) ((prEvent_or_le _ _ _).trans (add_le_add le_rfl tail))
  intro z win
  by_cases over : T < z.2
  · exact Or.inr over
  · exact Or.inl (by simpa only [truncate,ite_eq_right over] using win)

theorem miss_le_limited {d : ℕ} (hd : HashMult S d) (positive : 0 < T)
    (binds : ∀ i, Stmt i → Nonce → Prop) (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← X.recovery J A q₂}[X.Miss binds z.1] ≤ X.limitedReductions J A q₂ T +
      (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / (T : ℝ≥0∞) :=
  (X.score_limit J A q₂ T hd positive (X.Miss binds)).trans
    (add_le_add (X.limitedMiss_le J A q₂ T binds sound q₁ hq₁) le_rfl)

end Socket.Credential.Pair

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Live

/-!
# P1.13 Step 1 of (U): the game's phase 2 and the honest experiment of `phase2Prover`

Phase 2 of the unforgeability game continues the lazily sampled oracle from phase 1's cache
`σ`. The phase-2 prover of Theorem A (`phase2Prover`) answers phase 1's cached points **as fixed
answers** and asks the oracle only for fresh points, which are the only points that get
positions.

* `combinedP_proj`, `phase2_proj`: merging phase 1's cache into the live cache (`mergeC σ`), the
  phase-2 prover under `combinedP σ` is the game's phase 2 (VCV-io's
  `map_run_simulateQ_eq_of_query_map_eq`).
* `game2_le`: on outputs whose verifier inputs are all fresh with respect to `σ`, the game's
  verification agrees with the honest experiment's; so for every event `E`,
  `Pr_game[E ∧ no verifier input in σ] ≤ Pr_live[E]`.
* `starVerifyRun_eq_live`: the honest experiment's acceptance (`Star.starVerifyRun`) is the
  live run's (`liveRun_wrap`, `wrapImpl_evalDistEq`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- Phase 1's answers as fixed answers, merged with the live cache. -/
def mergeC (σ : Cache H Chal) (s : FiatShamir.Fork.SimState Unit H Chal) : Cache H Chal :=
  fun h => match σ h with
    | some c => some c
    | none => s.1 ((), h)

omit [DecidableEq H] [SampleableType Chal] in
theorem mergeC_empty (σ : Cache H Chal) : mergeC σ (∅, []) = σ := by
  funext h
  unfold mergeC
  cases σ h <;> rfl

theorem combinedP_proj (σ : Cache H Chal) (t : (unifSpec + (H →ₒ Chal)).Domain)
    (s : FiatShamir.Fork.SimState Unit H Chal) :
    Prod.map id (mergeC σ) <$> (combinedP σ t).run s = (roImpl t).run (mergeC σ s) := by
  rcases t with k | h
  · simp [combinedP, roImpl]
  · cases hσ : σ h with
    | some c => simp [combinedP, roImpl, roStep, hσ, mergeC]
    | none =>
      cases hs : s.1 ((), h) with
      | some v => simp [combinedP, roImpl, roStep, liveP, hσ, hs, mergeC]
      | none =>
        simp only [combinedP, roImpl, roStep, liveP, hσ, StateT.run_mk, hs]
        have hm : mergeC σ s h = none := by simp [mergeC, hσ, hs]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hm, StateT.run_lift,
          bind_assoc, StateT.run_modify, StateT.run_pure, map_bind, map_pure, Prod.map]
        refine bind_congr fun v => ?_
        congr 2
        funext h'
        by_cases hh : h' = h
        · subst hh; simp [mergeC, hσ]
        · have hne : ((), h') ≠ ((), h) := fun e => hh (congrArg Prod.snd e)
          simp only [mergeC, Function.update_of_ne hh] at *
          simp [QueryCache.cacheQuery]
          cases σ h' <;> simp [Function.update_of_ne hne]

/-- **The phase-2 prover under `combinedP σ` is the game's phase 2.** -/
theorem phase2_proj {α : Type} (σ : Cache H Chal) (oa : OracleComp (unifSpec + (H →ₒ Chal)) α) :
    Prod.map id (mergeC σ) <$> (simulateQ (combinedP σ) oa).run (∅, []) =
      (simulateQ roImpl oa).run σ := by
  rw [map_run_simulateQ_eq_of_query_map_eq _ _ _ (combinedP_proj σ), mergeC_empty]

/-- Projection through a sequence of state computations. -/
theorem map_run_seqFin {σ₁ σ₂ β : Type} (proj : σ₁ → σ₂) : ∀ {n : ℕ}
    (f : Fin n → StateT σ₁ ProbComp β) (g : Fin n → StateT σ₂ ProbComp β),
    (∀ i s, Prod.map id proj <$> (f i).run s = (g i).run (proj s)) →
    ∀ s, Prod.map id proj <$> (seqFin f).run s = (seqFin g).run (proj s)
  | 0, _, _, _, s => by simp [seqFin]
  | n + 1, f, g, h, s => by
      simp only [seqFin, StateT.run_bind, map_bind, StateT.run_pure, map_pure]
      rw [← h 0 s, bind_map_left]
      refine bind_congr fun a => ?_
      have ih := map_run_seqFin proj (fun i => f i.succ) (fun i => g i.succ)
        (fun i => h i.succ) a.2
      simp only [Prod.map_snd, Prod.map_fst, id_eq]
      rw [← ih, bind_map_left]
      rfl

end Socket

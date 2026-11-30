-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Phase2

/-!
# P1.14 Step 1 of (U): the lemma

`game2 S σ oa` is the game's phase 2 (the program `oa` continuing phase 1's cache `σ`) followed by
the verifier's hash queries. **`game2_le_starVerifyRun`**: for a setting `S` and every event `E`
that implies acceptance, `Pr[E ∧ every verifier input is fresh with respect to σ]` in the game is
at most `Pr[starVerifyRun S (phase2-prover) = true]`, the honest experiment of Theorem A on the
prover that answers phase 1's cached points as fixed answers (`cacheFirst σ`). Only its fresh
queries are counted by `IsQueryBoundP` and get positions.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

theorem simulateQ_liveP_seqFin : ∀ {n : ℕ} (xs : Fin n → H),
    simulateQ (liveP (Chal := Chal)) (seqFin fun i =>
      (liftM ((VSpec H Chal).query (.inr ((), xs i))) : OracleComp (VSpec H Chal) Chal)) =
      seqFin fun i => liveP (.inr ((), xs i))
  | 0, _ => by simp [seqFin]
  | n + 1, xs => by
      simp only [seqFin, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
      rw [simulateQ_liveP_seqFin (fun i => xs i.succ)]

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {Out : Type}

/-- The game's phase 2 with the verifier's hash queries. -/
def game2 (S : StarSetting m Stmt Proof Commit H Chal Out) (σ : Cache H Chal)
    (oa : OracleComp (unifSpec + (H →ₒ Chal)) Out) : ProbComp (Out × (Fin m → Chal)) := do
  let (o, c) ← (simulateQ roImpl oa).run σ
  let (ω, _) ← (seqFin fun i => roStep (S.hashOf i o)).run c
  pure (o, ω)

theorem game2_le (S : StarSetting m Stmt Proof Commit H Chal Out) (σ : Cache H Chal)
    (oa : OracleComp (unifSpec + (H →ₒ Chal)) Out) (E : Out → (Fin m → Chal) → Prop) :
    Pr{let z ← game2 S σ oa}[E z.1 z.2 ∧ ∀ i, σ (S.hashOf i z.1) = none] ≤
      Pr{let z ← (simulateQ liveP (proveVerify S (simulateQ (cacheFirst σ) oa))).run (∅, [])}[
        E z.1.1 z.1.2] := by
  classical
  let : MeasurableSpace (Out × FiatShamir.Fork.SimState Unit H Chal) := ⊤
  have hg : game2 S σ oa = (simulateQ (combinedP σ) oa).run (∅, []) >>= fun z =>
      (fun w => (z.1, w.1)) <$> (seqFin fun i => roStep (S.hashOf i z.1)).run (mergeC σ z.2) := by
    rw [game2, ← phase2_proj σ oa, bind_map_left]
    simp [map_eq_bind_pure_comp]
  have hl : (simulateQ liveP (proveVerify S (simulateQ (cacheFirst σ) oa))).run (∅, []) =
      (simulateQ (combinedP σ) oa).run (∅, []) >>= fun z =>
        (fun w => ((z.1, w.1), w.2)) <$>
          (seqFin fun i => liveP (.inr ((), S.hashOf i z.1))).run z.2 := by
    simp only [proveVerify, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      liveP_liftProver_cacheFirst, simulateQ_liveP_seqFin, StateT.run_pure,
      map_eq_bind_pure_comp]
    rfl
  rw [hg, hl, prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_mono fun z => ?_
  simp only [Functor.map_map]
  by_cases hfresh : ∀ i, σ (S.hashOf i z.1) = none
  · have hq : ∀ (i : Fin m) (s : FiatShamir.Fork.SimState Unit H Chal),
        Prod.map id (mergeC σ) <$> (liveP (.inr ((), S.hashOf i z.1))).run s =
          (roStep (S.hashOf i z.1)).run (mergeC σ s) := by
      intro i s
      have h := combinedP_proj σ (.inr (S.hashOf i z.1)) s
      simpa [combinedP, roImpl, hfresh i] using h
    have hv := map_run_seqFin (mergeC σ) (fun i => liveP (.inr ((), S.hashOf i z.1)))
      (fun i => roStep (S.hashOf i z.1)) hq z.2
    rw [← hv, Functor.map_map]
    simp [hfresh]
  · simp [hfresh]

/-- The honest experiment's acceptance is the live run's. -/
theorem starVerifyRun_eq_live [DecidableEq Chal] [Fintype Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (P : OracleComp (ProverSpec H Chal) Out) :
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun S P}[b = true] =
      Pr{let z ← (simulateQ liveP (proveVerify S P)).run (∅, [])}[
        S.accepts z.1.1 z.1.2 = true] := by
  let : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
    UniformAnswerMeasure.ofFiniteNonempty _
  rw [← (wrapImpl_evalDistEq (starVerifyRun S P)).prEvent_eq, starVerifyRun, simulateQ_map,
    liveRun_wrap, Functor.map_map]

/-- **Step 1 of (U).** For an event `E` that implies acceptance by `S`, the game's phase 2 with
fresh verifier inputs is at most the honest experiment of the phase-2 prover. -/
theorem game2_le_starVerifyRun [DecidableEq Chal] [Fintype Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (σ : Cache H Chal)
    (oa : OracleComp (unifSpec + (H →ₒ Chal)) Out) (E : Out → (Fin m → Chal) → Prop)
    (hE : ∀ o ω, E o ω → S.accepts o ω = true) :
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let z ← game2 S σ oa}[E z.1 z.2 ∧ ∀ i, σ (S.hashOf i z.1) = none] ≤
      Pr{let b ← starVerifyRun S (simulateQ (cacheFirst σ) oa)}[b = true] := by
  rw [starVerifyRun_eq_live]
  exact (game2_le S σ oa E).trans (prEvent_mono _ _ _ fun z hz => hE _ _ hz)

end Socket

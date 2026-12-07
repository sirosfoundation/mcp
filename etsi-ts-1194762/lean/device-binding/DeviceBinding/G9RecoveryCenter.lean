-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Phase2
import Socket.Proofs.Lift
import Star.PosRun.Bound

/-! # The original run of compatible socket extraction

The first lookup supplies the original output even if the compatible rounds fail.
The second component and complete-run count are the ordinary socket extractor's.
-/

open OracleComp OracleSpec Rewinding AnswerTape

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

omit [DecidableEq H] [Inhabited Chal] in
private noncomputable def centerCompatAlg (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (q : ℕ) :
    OracleComp (LookupSpec (q + m) Chal (RunOut m q Out))
      (Out × Option (Out × ((i : Fin m) → Proof i))) := do
  let c ← liftComp ($ᵗ (Fin (q + m) → Chal)) (LookupSpec (q + m) Chal (RunOut m q Out))
  let b ← look c
  if accRun S c b then
    (fun rs => (b.out, rs.map fun rs => algOut S (c, b, rs))) <$>
      untilFail (croundAt (fun i r => r.idx i) (verRun S) compat c b)
  else pure (b.out, none)

/-- The original prover output, the compatible extraction result, and the complete-run count. -/
noncomputable def socketExtractorWithCenter (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    ProbComp ((Out × Option (Out × ((i : Fin m) → Proof i))) × ℕ) :=
  fixedTape.attempt (posRun S P q) (centerCompatAlg S compat q)

omit [DecidableEq H] [Inhabited Chal] in
private theorem centerCompatAlg_forget (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (q : ℕ) :
    Prod.snd <$> centerCompatAlg S compat q = compatAlg S compat q := by
  simp only [centerCompatAlg, compatAlg, compatCore, map_bind]
  refine bind_congr fun c => ?_
  refine bind_congr fun b => ?_
  split <;> simp [Functor.map_map, algOut, Function.comp_def]
  rfl

/-- The extra output leaves both the extraction result and run count unchanged. -/
theorem socketExtractorWithCenter_forget (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    (fun r => (r.1.2, r.2)) <$> socketExtractorWithCenter S compat P q =
      socketExtractor S compat P q := by
  rw [socketExtractor, ← centerCompatAlg_forget]
  simp only [socketExtractorWithCenter, ResetPolicy.attempt, simulateQ_map, StateT.run_map,
    Functor.map_map]

omit [DecidableEq H] [Inhabited Chal] in
private theorem run_centerCompatAlg (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    (simulateQ (coins (S := ℕ) + counted F) (centerCompatAlg S compat q)).run 0 =
      ($ᵗ (Fin (q + m) → Chal) : ProbComp _) >>= fun c =>
        if accRun S c (F c) = true then
          (fun z => (((F c).out, z.1.map fun rs => algOut S (c, F c, rs)), z.2)) <$>
            (simulateQ (coins (S := ℕ) + counted F)
              (untilFail (croundAt (fun i r => r.idx i) (verRun S) compat c (F c)))).run 1
        else pure (((F c).out, none), 1) := by
  simp only [centerCompatAlg, simulateQ_bind, StateT.run_bind,
    QueryImpl.simulateQ_add_liftComp_left, coins_run, bind_map_left]
  refine bind_congr fun c => ?_
  simp only [look, QueryImpl.simulateQ_add_liftM_query_right, counted, StateT.run_bind,
    StateT.run_modify, StateT.run_pure, pure_bind]
  split <;> simp only [simulateQ_pure, StateT.run_pure, simulateQ_map, StateT.run_map]

/-- If siblings were found, they are paired with the original output of this attempt. -/
theorem socketExtractorWithCenter_agrees (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    {r : (Out × Option (Out × ((i : Fin m) → Proof i))) × ℕ}
    (hr : r ∈ support (socketExtractorWithCenter S compat P q))
    {o : Out} {π₂ : (i : Fin m) → Proof i} (hs : r.1.2 = some (o, π₂)) :
    r.1.1 = o := by
  rw [socketExtractorWithCenter,
    support_eq_of_evalDistEq (ResetPolicy.attempt_eagerTable fixedTape (posRun S P q) _),
    mem_support_bind_iff] at hr
  obtain ⟨F, -, hr⟩ := hr
  rw [run_centerCompatAlg, mem_support_bind_iff] at hr
  obtain ⟨c, -, hr⟩ := hr
  split_ifs at hr with hacc
  · rw [support_map] at hr
    obtain ⟨z, -, rfl⟩ := hr
    cases hz : z.1 with
    | none => simp [hz] at hs
    | some rs =>
      simp only [hz, Option.map_some, Option.some.injEq, Prod.mk.injEq, algOut] at hs
      exact hs.1
  · rw [support_pure, Set.mem_singleton_iff] at hr
    subst r
    simp at hs

private theorem socketExtractorWithCenter_posRun (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    (fun r => r.1.1) <$> socketExtractorWithCenter S compat P q =ᵈ
      (do
        let c ← $ᵗ (Fin (q + m) → Chal)
        RunOut.out <$> posRun S P q c) := by
  refine (EvalDistEq.map (ResetPolicy.attempt_eagerTable fixedTape (posRun S P q)
    (centerCompatAlg S compat q)) (fun r => r.1.1)).trans ?_
  simp only [map_bind, run_centerCompatAlg]
  refine EvalDistEq.trans (my := do
      let F ← fixedTape.eagerTable (posRun S P q)
      let c ← $ᵗ (Fin (q + m) → Chal)
      pure (F c).out) ?_ ?_
  · refine EvalDistEq.bind_right _ fun F => EvalDistEq.bind_right _ fun c => ?_
    split
    · simp only [Functor.map_map]
      rw [map_eq_bind_pure_comp]
      exact EvalDistEq.bind_const _ _
    · simp only [map_pure]
      exact EvalDistEq.refl _
  · refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro c
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
      EvalDistEq.map (eagerTable_entry S P q c) RunOut.out

/-- The original output has the phase-2 prover's law with the pre-nonce cache held fixed. -/
theorem socketExtractorWithCenter_phase2 (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (σ : Cache H Chal)
    (oa : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    (hq : IsQueryBoundP (simulateQ (cacheFirst σ) oa) (· matches .inr _) q) :
    (fun r => r.1.1) <$> socketExtractorWithCenter S compat (simulateQ (cacheFirst σ) oa) q =ᵈ
      Prod.fst <$> (simulateQ roImpl oa).run σ := by
  let P := simulateQ (cacheFirst σ) oa
  let : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
    UniformAnswerMeasure.ofFiniteNonempty _
  have hP : IsQueryBoundP P (fun t => t.isRight = true) q :=
    (isQueryBoundP_congr_pred fun t => by cases t <;> simp).mp hq
  have hpos : (do
        let c ← $ᵗ (Fin (q + m) → Chal)
        (simulateQ (posImpl c) (liveRun S P)).run' 0) =ᵈ liveRun S P :=
    (EvalDistEq.bind (uniformSample_evalDistEq_answerTape (q + m)) fun _ =>
      EvalDistEq.refl _).trans
      (posImpl_uniform (liveRun S P) (q + m) (liveRun_isQueryBoundP S P hP))
  refine (socketExtractorWithCenter_posRun S compat P q).trans ?_
  have hLive : (fun r => r.1.1) <$> simulateQ wrapImpl (liveRun S P) =ᵈ
      Prod.fst <$> (simulateQ roImpl oa).run σ := by
    rw [liveRun_wrap, proveVerify]
    dsimp only [P]
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      liveP_liftProver_cacheFirst, map_bind, map_pure]
    rw [← phase2_proj σ oa, Functor.map_map, map_eq_bind_pure_comp]
    exact EvalDistEq.bind_right _ fun r => EvalDistEq.bind_const _ _
  have h := (EvalDistEq.map (hpos.trans (wrapImpl_evalDistEq (liveRun S P)).symm)
      (fun r => r.1.1)).trans hLive
  simpa only [posRun, StateT.run'_eq, map_bind, Functor.map_map, runOut, Function.comp_def] using h

end Socket

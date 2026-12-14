-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.FirstAccepting.Theorem
import Socket.Proofs.Unforge.Phase2
import Star.PosRun.Bound

/-! # The initial lookup of first-accepting extraction

Keep the output of the one base lookup outside the optional result. The rounds
use only local verification. The pure final map applies the very same trace
filter as `FirstAccepting.core`, even when it discards all the siblings.
-/

open OracleComp OracleSpec Rewinding AnswerTape
namespace Socket.FirstAccepting
open Star

variable {m n : ℕ} {Chal α : Type}

/-- Retain the base on failure as well as on success. Compatibility cannot start a new round. -/
def finish (idx : Fin m → α → Option (Fin n)) (compat : Fin m → Chal → Chal → Bool)
    (c : Fin n → Chal) (b : α) (rs : Option (Fin m → Chal × α)) :
    α × Option (Trace m n Chal α) :=
  (b, (rs.map fun siblings => (c, b, siblings)).filter (keep idx compat))

variable [DecidableEq Chal] [Fintype Chal]

/-- A rejected centre makes no further lookups. -/
noncomputable def rounds (acc : (Fin n → Chal) → α → Bool)
    (idx : Fin m → α → Option (Fin n)) (ver : Fin m → α → Chal → Bool)
    (c : Fin n → Chal) (b : α) :
    OracleComp (LookupSpec n Chal α) (Option (Fin m → Chal × α)) :=
  if acc c b then untilFail (roundAt idx ver c b) else pure none

variable {Stmt Proof Commit : Fin m → Type} {H Out : Type} [SampleableType Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)

noncomputable def algWithCenter (q : ℕ) :
    OracleComp (LookupSpec (q + m) Chal (RunOut m q Out))
      (Out × Option (Out × ((i : Fin m) → Proof i))) := do
  let c ← liftComp ($ᵗ (Fin (q + m) → Chal)) (LookupSpec (q + m) Chal (RunOut m q Out))
  let b ← look c
  let rs ← rounds (accRun S) (fun i r => r.idx i) (verRun S) c b
  let z := finish (fun i r => r.idx i) (fun i => (κ i).compat) c b rs
  pure (z.1.out, z.2.map (algOut S))

theorem algWithCenter_forget (q : ℕ) :
    Prod.snd <$> algWithCenter S κ q = alg S κ q := by
  simp only [algWithCenter, alg, core, starCore, rounds, map_bind]
  refine bind_congr fun c => bind_congr fun b => ?_
  split <;> simp [finish]

/-- The first lookup counts once, including on rejection or subsequent failure. -/
theorem run_algWithCenter (q : ℕ) (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    (simulateQ (coins (S := ℕ) + counted F) (algWithCenter S κ q)).run 0 =
      ($ᵗ (Fin (q + m) → Chal) : ProbComp _) >>= fun c => (do
        let (rs, count) ← (simulateQ (coins (S := ℕ) + counted F)
          (rounds (accRun S) (fun i r => r.idx i) (verRun S) c (F c))).run 1
        let z := finish (fun i (r : RunOut m q Out) => r.idx i) (fun i => (κ i).compat) c (F c) rs
        pure ((z.1.out, z.2.map (algOut S)), count)) := by
  simp only [algWithCenter, simulateQ_bind, StateT.run_bind,
    QueryImpl.simulateQ_add_liftComp_left, coins_run, bind_map_left]
  refine bind_congr fun c => ?_
  simp only [look, QueryImpl.simulateQ_add_liftM_query_right, counted, StateT.run_bind,
    StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]

variable [DecidableEq H] [Inhabited Chal]

/-- One frozen tape, one centre and the complete-run count of first-accepting extraction. -/
noncomputable def extractWithCenter (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :=
  fixedTape.attempt (posRun S P q) (algWithCenter S κ q)

theorem extractWithCenter_forget (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :
    (fun r => (r.1.2, r.2)) <$> extractWithCenter S κ q P = extract S κ q P := by
  rw [extract, ← algWithCenter_forget]
  simp only [extractWithCenter, ResetPolicy.attempt, simulateQ_map, StateT.run_map,
    Functor.map_map]

/-- A successful result always refers to this attempt's retained original. -/
theorem extractWithCenter_agrees (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out)
    {r : (Out × Option (Out × ((i : Fin m) → Proof i))) × ℕ}
    (hr : r ∈ support (extractWithCenter S κ q P))
    {o : Out} {π₂ : (i : Fin m) → Proof i} (hs : r.1.2 = some (o, π₂)) :
    r.1.1 = o := by
  rw [extractWithCenter,
    support_eq_of_evalDistEq (ResetPolicy.attempt_eagerTable fixedTape (posRun S P q) _)] at hr
  simp only [run_algWithCenter, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨F, -, c, -, ⟨rs, count⟩, -, rfl⟩ := hr
  cases rs with
  | none => simp [finish] at hs
  | some rs =>
    simp only [finish, Option.map_some, Option.filter_some] at hs
    split at hs
    · exact (Prod.mk.inj (Option.some.inj hs)).1
    · contradiction

theorem extractWithCenter_posRun (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :
    (fun r => r.1.1) <$> extractWithCenter S κ q P =ᵈ
      (do
        let c ← $ᵗ (Fin (q + m) → Chal)
        RunOut.out <$> posRun S P q c) := by
  refine (EvalDistEq.map (ResetPolicy.attempt_eagerTable fixedTape (posRun S P q)
    (algWithCenter S κ q)) (fun r => r.1.1)).trans ?_
  simp only [map_bind, run_algWithCenter, map_pure, finish]
  refine EvalDistEq.trans (my := do
      let F ← fixedTape.eagerTable (posRun S P q)
      let c ← $ᵗ (Fin (q + m) → Chal)
      pure (F c).out) ?_ ?_
  · exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
      EvalDistEq.bind_const _ _
  · refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro c
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
      EvalDistEq.map (eagerTable_entry S P q c) RunOut.out

/-- This marginal includes prior cache hits. Only the prover is mediated by `cacheFirst`. -/
theorem extractWithCenter_phase2 (σ : Cache H Chal)
    (oa : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    (hq : IsQueryBoundP (simulateQ (cacheFirst σ) oa) (· matches .inr _) q) :
    (fun r => r.1.1) <$> extractWithCenter S κ q (simulateQ (cacheFirst σ) oa) =ᵈ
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
  refine (extractWithCenter_posRun S κ q P).trans ?_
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

end Socket.FirstAccepting

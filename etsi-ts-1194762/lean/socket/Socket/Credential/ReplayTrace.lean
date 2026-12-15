-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.PositionAnswers

/-! # The first-accepting algorithm with its full original verifier trace

Both rejected and accepted runs retain the original. The extra output is
a projection of the already sampled tape and lookup row. It does not
query the prover or the challenge oracle again. -/

open OracleComp OracleSpec ENNReal Rewinding AnswerTape
namespace Socket.Credential.Trace
open Star FirstAccepting

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : Fin m → PairSlot Chal)

noncomputable def algorithm (q : ℕ) :
    OracleComp (LookupSpec (q+m) Chal (RunOut m q Out))
      ((Out × (Fin m → Chal)) × Option (Out × (∀ i, Proof i))) := do
  let c ← liftComp ($ᵗ (Fin (q + m) → Chal)) (LookupSpec (q+m) Chal (RunOut m q Out))
  let b ← look c
  if accRun S c b then
    let rs ← untilFail (roundAt (fun i r => r.idx i) (verRun S) c b)
    let t := (rs.map fun siblings => (c,b,siblings)).filter
      (keep (fun i r => r.idx i) (fun i => (κ i).compat))
    pure (recover c b,t.map (algOut S))
  else pure (recover c b,none)

omit [DecidableEq H] in
theorem forget (q : ℕ) :
    Prod.snd <$> algorithm S κ q = alg S κ q := by
  simp only [algorithm, alg, core, starCore, map_bind]
  refine bind_congr fun c => bind_congr fun b => ?_
  split <;> simp

omit [DecidableEq H] in
theorem on_table (q : ℕ) (F : (Fin (q+m) → Chal) → RunOut m q Out) :
    (simulateQ (coins (S := ℕ) + counted F) (algorithm S κ q)).run 0 =
      ($ᵗ (Fin (q + m) → Chal) : ProbComp _) >>= fun c =>
        if accRun S c (F c) then
          (fun z =>
            let t := (z.1.map fun siblings => (c,F c,siblings)).filter
              (keep (fun i r => r.idx i) (fun i => (κ i).compat))
            ((recover c (F c),t.map (algOut S)),z.2)) <$>
            (simulateQ (coins (S := ℕ) + counted F)
              (untilFail (roundAt (fun i r => r.idx i) (verRun S) c (F c)))).run 1
        else pure ((recover c (F c),none),1) := by
  simp only [algorithm, simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left,
    coins_run, bind_map_left]
  refine bind_congr fun c => ?_
  simp only [look, QueryImpl.simulateQ_add_liftM_query_right, counted, StateT.run_bind,
    StateT.run_modify, StateT.run_pure, pure_bind]
  split <;> simp [simulateQ_bind,StateT.run_bind,map_eq_bind_pure_comp]

noncomputable def replay (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :=
  fixedTape.attempt (posRun S P q) (algorithm S κ q)

theorem forget_law (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :
    (fun z => (z.1.2,z.2)) <$> replay S κ q P = extract S κ q P := by
  rw [extract, ← forget S κ]
  simp only [replay, ResetPolicy.attempt, simulateQ_map, StateT.run_map, Functor.map_map]

theorem same_original (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out)
    {r} (h : r ∈ support (replay S κ q P))
    {o : Out} {π : ∀ i, Proof i} (hs : r.1.2 = some (o,π)) :
    r.1.1.1 = o ∧ S.accepts o r.1.1.2 = true := by
  rw [replay,support_eq_of_evalDistEq (ResetPolicy.attempt_eagerTable fixedTape (posRun S P q) _)] at h
  simp only [on_table,mem_support_bind_iff] at h
  obtain ⟨F,_,c,_,hr⟩ := h
  split at hr
  next ok =>
    rw [support_map] at hr
    obtain ⟨⟨rs,_⟩,_,rfl⟩ := hr
    have e : (F c).out = o := by
      cases rs with
      | none => simp at hs
      | some rs =>
        simp only [Option.map_some,Option.filter_some] at hs
        split at hs
        · exact (Prod.mk.inj (Option.some.inj hs)).1
        · contradiction
    exact ⟨e, e ▸ recover_accept S c (F c) ok⟩
  next =>
    simp at hr
    subst r
    contradiction

theorem first_law (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :
    (fun r => r.1.1) <$> replay S κ q P =ᵈ
      (do
        let c ← $ᵗ (Fin (q + m) → Chal)
        recover c <$> posRun S P q c) := by
  refine (EvalDistEq.map (ResetPolicy.attempt_eagerTable fixedTape (posRun S P q)
      (algorithm S κ q)) (fun r => r.1.1)).trans ?_
  simp only [map_bind, on_table]
  refine EvalDistEq.trans (my := do
    let F ← fixedTape.eagerTable (posRun S P q)
    let c ← $ᵗ (Fin (q + m) → Chal)
    pure (recover c (F c))) ?_ ?_
  · refine EvalDistEq.bind_right _ fun F => EvalDistEq.bind_right _ fun c => ?_
    split
    · simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply]
      exact EvalDistEq.bind_const _ _
    · simp
  · refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro c
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
      EvalDistEq.map (eagerTable_entry S P q c) (recover c)

theorem original_law (σ : Cache H Chal)
    (oa : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    (hq : IsQueryBoundP (simulateQ (cacheFirst σ) oa) (· matches .inr _) q) :
    (fun r => fromLive σ S r.1.1) <$>
      replay S κ q (simulateQ (cacheFirst σ) oa) =ᵈ game2 S σ oa := by
  refine EvalDistEq.trans ?_ (positional_law S σ oa q hq)
  simpa only [map_bind,Functor.map_map,Function.comp_def] using
    (first_law S κ q (simulateQ (cacheFirst σ) oa)).map (fromLive σ S)

end Socket.Credential.Trace

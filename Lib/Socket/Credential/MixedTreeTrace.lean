-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.PositionAnswers

import Socket.Proofs.TreeM.Full

/-! # Counted tree replay retaining the original packet and verifier answers

Record the centre before any collection of siblings. Even if the centre is
rejected or a later node fails, its original answers can be read from the
same positional row. Forgetting the row gives the named tree extractor. -/

open OracleComp OracleSpec ENNReal Rewinding AnswerTape
namespace Socket.Credential.TreeTrace
open Star Trace

variable {m n : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  (S : StarSetting m Stmt Proof Commit H Chal Out) (L : TreeLayout m Chal Out n)

noncomputable def forest {q : ℕ} (c : Fin (q+m) → Chal) (b : RunOut m q Out) :=
  untilFail fun t => treeNode (L.proof t).rounds (fun i r => r.idx i)
    (verRun S) (L.proof t).rounds c b

noncomputable def algorithm (q : ℕ) :
    OracleComp (LookupSpec (q+m) Chal (RunOut m q Out))
      ((Out × (Fin m → Chal)) × Option (Out × (∀ i, (L.proof i).Wit S))) := do
  let c ← liftComp ($ᵗ (Fin (q + m) → Chal)) (LookupSpec (q+m) Chal (RunOut m q Out))
  let b ← look c
  if accRun S c b then
    let rs ← forest S L c b
    pure (recover c b,rs.map fun f => (b.out,fun t => treeWit S (L.proof t) (f t)))
  else pure (recover c b,none)

omit [DecidableEq H] in
theorem forget (q : ℕ) :
    Prod.snd <$> algorithm S L q = treeExtractor S L q := by
  simp only [algorithm,treeExtractor,treeCoreM,map_bind]
  refine bind_congr fun c => bind_congr fun b => ?_
  split
  · simp only [map_bind,map_pure,forest]
    refine bind_congr fun z => ?_
    cases z <;> rfl
  · rfl

omit [DecidableEq H] in
theorem on_table (q : ℕ) (F : (Fin (q+m) → Chal) → RunOut m q Out) :
    (simulateQ (coins (S := ℕ) + counted F) (algorithm S L q)).run 0 =
      ($ᵗ (Fin (q + m) → Chal) : ProbComp _) >>= fun c =>
        if accRun S c (F c) then
          (fun z => ((recover c (F c),z.1.map fun f =>
            ((F c).out,fun t => treeWit S (L.proof t) (f t))),z.2)) <$>
            (simulateQ (coins (S := ℕ) + counted F) (forest S L c (F c))).run 1
        else pure ((recover c (F c),none),1) := by
  simp only [algorithm, simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left,
    coins_run, bind_map_left]
  refine bind_congr fun c => ?_
  simp only [look, QueryImpl.simulateQ_add_liftM_query_right, counted, StateT.run_bind,
    StateT.run_modify, StateT.run_pure, pure_bind]
  split <;> simp [simulateQ_bind,StateT.run_bind,map_eq_bind_pure_comp]

noncomputable def replay (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :=
  fixedTape.attempt (posRun S P q) (algorithm S L q)

theorem forget_law (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :
    (fun z => (z.1.2,z.2)) <$> replay S L q P =
      fixedTape.attempt (posRun S P q) (treeExtractor S L q) := by
  rw [← forget S L]
  simp only [replay, ResetPolicy.attempt, simulateQ_map, StateT.run_map, Functor.map_map]

theorem same_original (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out)
    {r} (h : r ∈ support (replay S L q P))
    {o : Out} {π : ∀ i, (L.proof i).Wit S} (hs : r.1.2 = some (o,π)) :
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
      | some rs => exact (Prod.mk.inj (Option.some.inj hs)).1
    exact ⟨e, e ▸ recover_accept S c (F c) ok⟩
  next =>
    simp at hr
    subst r
    contradiction

theorem first_law (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :
    (fun r => r.1.1) <$> replay S L q P =ᵈ
      (do
        let c ← $ᵗ (Fin (q + m) → Chal)
        recover c <$> posRun S P q c) := by
  refine (EvalDistEq.map (ResetPolicy.attempt_eagerTable fixedTape (posRun S P q)
      (algorithm S L q)) (fun r => r.1.1)).trans ?_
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
      replay S L q (simulateQ (cacheFirst σ) oa) =ᵈ game2 S σ oa := by
  refine EvalDistEq.trans ?_ (positional_law S σ oa q hq)
  simpa only [map_bind,Functor.map_map,Function.comp_def] using
    (first_law S L q (simulateQ (cacheFirst σ) oa)).map (fromLive σ S)

end Socket.Credential.TreeTrace

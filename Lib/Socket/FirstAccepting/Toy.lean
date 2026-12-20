-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Restrict
import Mathlib.Tactic.NormNum

/-! # A positive test of the winner-restricted pair slot

One private coin selects a hash input. The prover makes one random-oracle
query and returns its answer in the proof. The verifier's query is a cache
hit. The challenge set has eight elements and the compatibility view groups
them into adjacent pairs. The winning predicate retains six challenges.
-/

open OracleComp OracleSpec ENNReal Star Rewinding

namespace Socket.FirstAccepting.Toy

abbrev Choice := Fin 2
abbrev Chal := Fin 8
abbrev Out := Choice × Chal

def setting : StarSetting 1 (fun _ => Choice) (fun _ => Chal) (fun _ => Unit) Choice Chal Out where
  fs _ := ⟨fun _ _ => true, fun _ _ => (), fun _ proof => proof⟩
  stmt _ := Prod.fst
  proof _ := Prod.snd
  hashIn _ s _ := s
  hashIn_inj _ _ _ _ _ h := ⟨h, Subsingleton.elim _ _⟩
  ok _ := true

def prover : OracleComp (ProverSpec Choice Chal) Out := do
  let choice ← liftM ((ProverSpec Choice Chal).query (.inl 1))
  let response ← liftM ((ProverSpec Choice Chal).query (.inr choice))
  pure (choice, response)

def W (o : Out) : Prop := o.2.val < 6

def slot : Fin 1 → PairSlot Chal := fun _ => slot1 (fun c : Chal => c.val / 2) 2

theorem incompatible_exact (i : Fin 1) (c : Chal) :
    (Finset.univ.filter fun x => (slot i).compat c x = false).card = 2 := by
  have h : ∀ a : Chal, (Finset.univ.filter fun x => (slot 0).compat a x = false).card = 2 := by
    decide +kernel
  exact h c

theorem slotBound : ∀ i, (slot i).Bound ∧ (slot i).ell ≤ 2 := by
  intro i
  refine ⟨fun c => ⟨by simp [slot, slot1], (incompatible_exact i c).le⟩, le_rfl⟩

theorem hashMultiplicity : HashMult setting 1 := hashMultCard setting

theorem queryBound : IsQueryBoundP prover (· matches .inr _) 1 := by
  let p : (ProverSpec Choice Chal).Domain → Prop := (· matches .inr _)
  have hCoin : IsQueryBoundP (liftM ((ProverSpec Choice Chal).query (.inl 1))) p 0 :=
    (isQueryBoundP_query_iff p _ 0).mpr (by simp [p])
  have hQuery (choice : Choice) :
      IsQueryBoundP (liftM ((ProverSpec Choice Chal).query (.inr choice))) p 1 :=
    (isQueryBoundP_query_iff p _ 1).mpr (fun _ => Nat.one_pos)
  exact isQueryBoundP_bind hCoin (fun _ _ =>
    isQueryBoundP_bind (hQuery _) (fun _ _ => isQueryBoundP_pure _ _ 0))

def tableEntry (choice : Choice) (c : Fin 2 → Chal) : RunOut 1 1 Out where
  out := (choice, c 0)
  idx _ := some 0

private theorem proveVerify_normal : proveVerify setting prover = (do
    let b ← liftM ((VSpec Choice Chal).query (.inl 1))
    let x ← liftM ((VSpec Choice Chal).query (.inr ((), b)))
    let y ← liftM ((VSpec Choice Chal).query (.inr ((), b)))
    pure ((b, x), Fin.cons y Fin.elim0)) := by
  simp [proveVerify, liftProver, prover, liftImpl, seqFin, setting, StarSetting.hashOf,
    simulateQ_bind, bind_assoc]

theorem posRun_eq_coin (c : Fin 2 → Chal) :
    posRun setting prover 1 c = (fun b => tableEntry b c) <$> (liftM (unifSpec.query 1)) := by
  rw [posRun_eq, proveVerify_normal]
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, fusedImpl_inl_run, bind_map_left, map_bind, map_pure]
  rw [← bind_pure_comp]
  refine bind_congr fun b => ?_
  rw [fusedImpl_inr_run_none _ _ _ (by simp), pure_bind]
  rw [fusedImpl_inr_run_some _ _ _ (QueryCache.cacheQuery_self _ _ _), pure_bind]
  simp [posAnswer, runOut, posIdx, StarSetting.hashOf, setting, tableEntry]

theorem tableEntry_accepts (b : Choice) (c : Fin 2 → Chal) :
    accRun setting c (tableEntry b c) = true := by
  simp [accRun, goodAt, tableEntry, setting, CompactFS.accepts, List.finRange_succ]

/-- A winning centre can get a locally accepting but incompatible first replay. -/
theorem acceptsIncompatibleChild :
    let c : Fin 2 → Chal := fun _ => 0
    let child := Function.update c 0 (1 : Chal)
    W (tableEntry 0 c).out ∧ (1 : Chal) ≠ c 0 ∧
      accRun setting child (tableEntry 0 child) = true ∧ (slot 0).compat (c 0) 1 = false := by
  exact ⟨show (0 : Chal).val < 6 from by decide, by decide +kernel, tableEntry_accepts _ _,
    by decide +kernel⟩

private def honestResult (b : Choice) (c : Chal) :
    (Out × (Fin 1 → Chal)) × FiatShamir.Fork.SimState Unit Choice Chal :=
  (((b, c), Fin.cons c Fin.elim0), ((∅ : (Unit × Choice →ₒ Chal).QueryCache).cacheQuery ((), b) c,
    [((), b)]))

open FiatShamir.Fork in
private theorem liveRun_normal : liveRun setting prover = (do
    let b ← wrappedUniformQuery Chal 1
    let c ← wrappedChallengeQuery Chal
    pure (honestResult b c)) := by
  unfold liveRun
  rw [proveVerify_normal]
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  rw [unifForward_run]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  have hmiss := roImpl_run_none (Chal := Chal) Unit (((), b) : Unit × Choice)
    (∅ : (Unit × Choice →ₒ Chal).QueryCache) [] (by simp)
  rw [hmiss]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun c => ?_
  have hhit := roImpl_run_some Unit (((), b) : Unit × Choice)
    ((∅ : (Unit × Choice →ₒ Chal).QueryCache).cacheQuery ((), b) c) [((), b)] c
    (QueryCache.cacheQuery_self _ _ _)
  rw [List.nil_append, hhit, pure_bind]
  rfl

noncomputable local instance : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
  UniformAnswerMeasure.ofFiniteNonempty _

private theorem winningChallengeCount : (Finset.univ.filter fun c : Chal => c.val < 6).card = 6 := by
  decide +kernel

private theorem sixEighths : (6 : ℝ≥0∞) / 8 = 3 / 4 := by
  have h : (6 : NNReal) / 8 = 3 / 4 := by norm_num
  simpa [ENNReal.coe_div] using congrArg (fun x : NNReal => (x : ℝ≥0∞)) h

open FiatShamir.Fork in
/-- The honest restricted verifier accepts with the exact positive probability 6/8. -/
theorem winnerAcceptance :
    Pr{let b ← starVerifyRun (restrictS setting W) prover}[b = true] = (3 : ℝ≥0∞) / 4 := by
  have hlive : liveRun (restrictS setting W) prover = liveRun setting prover := rfl
  have accept (b : Choice) (c : Chal) :
      (restrictS setting W).accepts (honestResult b c).1.1 (honestResult b c).1.2 = true ↔
        c.val < 6 := by
    change (restrictS setting W).accepts (b, c) (Fin.cons c Fin.elim0) = true ↔ W (b, c)
    simp [restrictS, setting, StarSetting.accepts, CompactFS.accepts,
      List.finRange_succ]
  calc
    _ = Pr{let _b ← wrappedUniformQuery Chal 1; let c ← wrappedChallengeQuery Chal}[c.val < 6] := by
      simp only [starVerifyRun, hlive, liveRun_normal, prEvent_norm, accept]
    _ = Pr{let c ← wrappedChallengeQuery Chal}[c.val < 6] := by
      exact prEvent_bind_const _ _
    _ = _ := by
      have hprob := prEvent_liftM_query_eq_card_div (spec := wrappedSpec Chal) (Sum.inr ())
        (fun c : Chal => c.val < 6)
      refine hprob.trans ?_
      change ((Finset.univ.filter fun c : Chal => c.val < 6).card : ℝ≥0∞) / Fintype.card Chal = _
      rw [winningChallengeCount, Fintype.card_fin]
      exact sixEighths

theorem positiveMargin :
    ((1 : ℝ≥0∞) * (1 + 1) * 2) / Fintype.card Chal <
      Pr{let b ← starVerifyRun (restrictS setting W) prover}[b = true] := by
  rw [winnerAcceptance]
  rw [Fintype.card_fin]
  norm_num
  have h : (4 : NNReal) / 8 < 3 / 4 := by norm_num
  simpa [ENNReal.coe_div] using ENNReal.coe_lt_coe.mpr h

private theorem runWorld_normal (w : FixedTape.tapeSpec.QueryCache) (c : Fin 2 → Chal) :
    (fixedTape.runWorld (posRun setting prover 1) c).run w =
      (fun r => (tableEntry r.1 c, r.2)) <$> (FixedTape.tapeSpec.randomOracle (1, 0)).run w := by
  change (fun z => (z.1, z.2.1)) <$>
    (simulateQ FixedTape.answer (posRun setting prover 1 c)).run (w, fun _ => 0) = _
  rw [posRun_eq_coin, simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map,
    FixedTape.answer_run, Functor.map_map]

/-- Every realizable replay table uses one selector throughout all challenge vectors. -/
theorem eagerTable_freezes_selector {F : (Fin 2 → Chal) → RunOut 1 1 Out}
    (hF : F ∈ support (fixedTape.eagerTable (posRun setting prover 1))) :
    ∃ choice : Choice, ∀ c, F c = tableEntry choice c := by
  obtain ⟨w, hw⟩ := fixedTape.eagerTable_settled (posRun setting prover 1) hF
  change FixedTape.tapeSpec.QueryCache at w
  have hw' (c : Fin 2 → Chal) :
      (fun r => (tableEntry r.1 c, r.2)) <$> (FixedTape.tapeSpec.randomOracle (1, 0)).run w =
        (pure (F c, w) : ProbComp (RunOut 1 1 Out × FixedTape.tapeSpec.QueryCache)) :=
    (runWorld_normal w c).symm.trans (hw c)
  obtain ⟨r, hr⟩ := support_nonempty ((FixedTape.tapeSpec.randomOracle (1, 0)).run w)
  let c₀ : Fin 2 → Chal := fun _ => 0
  have hhit : (tableEntry r.1 c₀, r.2) ∈ support ((fun r => (tableEntry r.1 c₀, r.2)) <$>
      (FixedTape.tapeSpec.randomOracle (1, 0)).run w) := by
    rw [support_map]
    exact ⟨r, hr, rfl⟩
  rw [hw' c₀, support_pure, Set.mem_singleton_iff] at hhit
  have hc := QueryImpl.withCaching_run_caches uniformSampleImpl (1, 0) w r hr
  rw [(Prod.mk.inj hhit).2] at hc
  refine ⟨r.1, fun c => ?_⟩
  have he := hw' c
  rw [randomOracle.run_eq, hc, map_pure] at he
  have hs : (F c, w) ∈ support (pure (F c, w) : ProbComp (RunOut 1 1 Out × FixedTape.tapeSpec.QueryCache)) := by
    simp
  rw [← he, support_pure, Set.mem_singleton_iff] at hs
  exact congrArg Prod.fst hs

/-- The accepted winning region has the same positive measure on every realizable replay table. -/
theorem tableWinnerAcceptance {F : (Fin 2 → Chal) → RunOut 1 1 Out}
    (hF : F ∈ support (fixedTape.eagerTable (posRun setting prover 1))) :
    Pr{let c ← $ᵗ (Fin 2 → Chal)}[accRun setting c (F c) = true ∧ W (F c).out] = (3 : ℝ≥0∞) / 4 := by
  obtain ⟨b, hb⟩ := eagerTable_freezes_selector hF
  have hp : ∀ c, (accRun setting c (F c) = true ∧ W (F c).out) ↔ (c 0).val < 6 := by
    intro c
    rw [hb c, tableEntry_accepts]
    simp [W, tableEntry]
  refine (prEvent_congr _ _ _ hp).trans ?_
  have hProjection : Pr{let c ← $ᵗ (Fin 2 → Chal)}[(c 0).val < 6] =
      Pr{let pair ← $ᵗ (Chal × Chal)}[pair.1.val < 6] :=
    SampleableType.prEvent_uniformSample_equiv (finTwoArrowEquiv Chal) fun p => p.1.val < 6
  calc
    _ = _ := hProjection
    _ = Pr{let c ← $ᵗ Chal}[c.val < 6] :=
      SampleableType.prEvent_uniformSample_fst (β := Chal) (fun c : Chal => c.val < 6)
    _ = _ := by
      have h := SampleableType.prEvent_uniformSample (fun c : Chal => c.val < 6)
      rw [h, winningChallengeCount, Fintype.card_fin]
      exact sixEighths

end Socket.FirstAccepting.Toy

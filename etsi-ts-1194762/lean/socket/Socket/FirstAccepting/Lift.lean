-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.FirstAccepting.TableSemantics

namespace Socket.FirstAccepting

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)

omit [DecidableEq H] [Inhabited Chal] in
/-- The output map of the counted postfilter table run is the replay oracle simulation. -/
theorem alg_run (q : ℕ) (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    (simulateQ (coins (S := ℕ) + counted F) (alg S κ q)).run 0 =
      outMap S <$> table F (accRun S) (fun i r => r.idx i) (verRun S) (fun i => (κ i).compat) := by
  rw [alg, simulateQ_map, StateT.run_map]
  rfl

/-- All rounds in the real extractor share the one frozen prover tape of the eager table. -/
theorem extract_evalDistEq (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :
    extract S κ q P =ᵈ (do
      let F ← fixedTape.eagerTable (posRun S P q)
      outMap S <$> table F (accRun S) (fun i r => r.idx i) (verRun S) (fun i => (κ i).compat)) := by
  have h := ResetPolicy.attempt_eagerTable fixedTape (posRun S P q) (alg S κ q)
  simp only [alg_run] at h
  exact h

/-- In a realizable replay table, the fixed-tape prefix law turns the retained local
verifications into compatible pairs for the original base presentation. -/
theorem retained_compatPairs (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out)
    (F : (Fin (q + m) → Chal) → RunOut m q Out)
    (hF : F ∈ support (fixedTape.eagerTable (posRun S P q)))
    {r : Trace m (q + m) Chal (RunOut m q Out)} {k : ℕ}
    (hr : (some r, k) ∈ support
      (table F (accRun S) (fun i r => r.idx i) (verRun S) (fun i => (κ i).compat))) :
    r.2.1 = F r.1 ∧ S.ok r.2.1.out = true ∧
      CompatPairs S κ r.2.1.out (fun i => S.proof i (r.2.2 i).2.out) := by
  obtain ⟨c, b, rs⟩ := r
  obtain ⟨hb, hacc, hround⟩ := table_shape F (accRun S) (fun i r => r.idx i) (verRun S)
    (fun i => (κ i).compat) hr
  change b = F c at hb
  subst b
  refine ⟨rfl, accRun_ok S hacc, fun i => ?_⟩
  obtain ⟨j, hj, hx, hcomp, ha, hidx, hver⟩ := hround i
  obtain ⟨j', hj', hbase⟩ := accRun_hT S F c hacc i
  rw [hj] at hj'
  cases hj'
  have hcc : ∀ l, l < j → c l = Function.update c j (rs i).1 l := fun l hl =>
    (Function.update_of_ne (ne_of_lt hl) _ _).symm
  have hi' : (F (Function.update c j (rs i).1)).idx i = some j := ha ▸ hidx
  obtain ⟨hstmt, hfm⟩ := eagerTable_stmt_firstMsg_eq S P q hF hcc hj hi'
  beta_reduce
  rw [ha] at hver ⊢
  simp only [verRun, CompactFS.accepts, Bool.and_eq_true, decide_eq_true_eq] at hbase hver
  rw [← hstmt] at hver hfm
  refine ⟨⟨hbase.1, hver.1, hfm, by rw [hbase.2, hver.2]; exact hx.symm⟩, ?_⟩
  rw [hbase.2, hver.2]
  exact hcomp

/-- The fixed-table winner bound gives the frozen replay statement at every realizable table,
with that table's own acceptance probability. -/
theorem replay_of_table (hTable : tableStatement (Chal := Chal)) (d ℓ : ℕ) :
    replayStatement S κ d ℓ := by
  intro hd hκ q P _ W F hF
  have hT := hTable m (q + m) d ℓ F (accRun S) (fun i r => r.idx i) (verRun S)
    (fun i => (κ i).compat) (fun r => W r.out) (compat_bounds hκ) (accRun_hT S F)
    (eagerTablePosMult S d hd P q F hF)
  simp only [Nat.cast_add] at hT
  refine ⟨?_, hT.2.1⟩
  refine hT.1.trans
    (prEvent_mono_of_support _ _ _ fun z hz hw => ?_)
  obtain ⟨r, hr, hw⟩ := hw
  have hmem : (some r, z.2) ∈ support
      (table F (accRun S) (fun i r => r.idx i) (verRun S) (fun i => (κ i).compat)) := by
    rw [← hr]
    exact hz
  obtain ⟨hb, hok, hp⟩ := retained_compatPairs S κ q P F hF hmem
  exact ⟨r, hr, hb, hok, hw, hp⟩

/-- The expected complete-run count follows from the original Star cost, independently of W
and the slot compatibility bound. -/
theorem extract_cost (d : ℕ) (hd : HashMult S d) (q : ℕ)
    (P : OracleComp (ProverSpec H Chal) Out) :
    expRuns (extract S κ q P) ≤ 1 + (d * (q + m) : ℝ≥0∞) := by
  let : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out) := ⊤
  let raw := fun F : (Fin (q + m) → Chal) → RunOut m q Out =>
    table F (accRun S) (fun i r => r.idx i) (verRun S) (fun i => (κ i).compat)
  have heq := expectedCalls_eq_of_evalDistEq (extract_evalDistEq S κ q P)
  rw [expRuns_eq_expectedCalls, heq, expectedCalls_bind]
  calc
    _ ≤ (∫⁻ _F, (1 + (d * (q + m) : ℝ≥0∞)) ∂𝒟[fixedTape.eagerTable (posRun S P q)]) := by
      refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun F hF => ?_)
      have hCost := table_cost F (accRun S) (fun i r => r.idx i) (verRun S) (fun i => (κ i).compat)
        (accRun_hT S F) (eagerTablePosMult S d hd P q F hF)
      rw [expRuns_eq_expectedCalls] at hCost
      change expectedCalls (outMap S <$> raw F) ≤ _
      have hMap := expectedCalls_map_output (fun r => r.map (algOut S)) (raw F)
      change expectedCalls (outMap S <$> raw F) = expectedCalls (raw F) at hMap
      rw [hMap]
      simpa only [Nat.cast_add] using hCost
    _ = _ := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-- Averaging the per-table winner bound over the frozen tape gives the same postfilter
extractor for every fixed output predicate `W`. -/
theorem pair_of_table (hTable : tableStatement (Chal := Chal)) (d ℓ : ℕ) :
    pairStatement S κ d ℓ := by
  intro hd hκ q P hP W
  let : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
    UniformAnswerMeasure.ofFiniteNonempty _
  let : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out) := ⊤
  let raw := fun F : (Fin (q + m) → Chal) → RunOut m q Out =>
    table F (accRun S) (fun i r => r.idx i) (verRun S) (fun i => (κ i).compat)
  let won := fun z : Option (Out × ((i : Fin m) → Proof i)) × ℕ =>
    ∃ o π₂, z.1 = some (o, π₂) ∧ S.ok o = true ∧ W o ∧ CompatPairs S κ o π₂
  let loss : ℝ≥0∞ := (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal
  have hε := posRunFaithful (restrictS S W) P q hP
  have hpos : posRun (restrictS S W) P q = posRun S P q := rfl
  have havg :
      (∫⁻ F, Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true ∧ W (F c).out]
        ∂𝒟[fixedTape.eagerTable (posRun S P q)]) =
      Pr{let b ← starVerifyRun (restrictS S W) P}[b = true] := by
    calc
      _ = (∫⁻ F, Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun (restrictS S W) c (F c) = true]
          ∂𝒟[fixedTape.eagerTable (posRun S P q)]) := by
        refine lintegral_congr fun F => prEvent_congr _ _ _ (fun c => ?_)
        simp [accRun_restrict, Bool.and_eq_true]
      _ = _ := by rw [← hpos, avg_acc_eq (restrictS S W) P q, hε]
  have hReplay := replay_of_table S κ hTable d ℓ hd hκ q P hP W
  constructor
  · change Pr{let b ← starVerifyRun (restrictS S W) P}[b = true] - loss ≤
      Pr{let z ← (extract S κ q P)}[won z]
    calc
      _ = (∫⁻ F, Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true ∧ W (F c).out]
            ∂𝒟[fixedTape.eagerTable (posRun S P q)]) - loss := by rw [havg]
      _ ≤ (∫⁻ F, (Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true ∧ W (F c).out] -
            loss) ∂𝒟[fixedTape.eagerTable (posRun S P q)]) := lintegral_sub_le _ _ _
      _ ≤ (∫⁻ F, Pr{let z ← (outMap S <$> raw F)}[won z]
            ∂𝒟[fixedTape.eagerTable (posRun S P q)]) := by
        refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun F hF => ?_)
        refine (hReplay F hF).1.trans ?_
        simp only [prEvent_norm]
        refine prEvent_mono_of_support _ _ _ fun z _ hw => ?_
        obtain ⟨r, hr, -, hok, hw, hp⟩ := hw
        exact ⟨r.2.1.out, fun i => S.proof i (r.2.2 i).2.out, by simp [outMap, hr, algOut], hok, hw, hp⟩
      _ = _ := by
        rw [(extract_evalDistEq S κ q P).prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
  · exact extract_cost S κ d hd q P

end Socket.FirstAccepting

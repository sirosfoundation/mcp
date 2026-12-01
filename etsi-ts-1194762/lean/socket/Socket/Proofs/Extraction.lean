-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Lift
import StarSharp.Bridge
import Star.Main

/-!
# P1.8 (S′), (X′), (C′) and their forms at `d = m`

The assembly of star-sharp's `starExtractionSharp` and `starExtractorCostSharp` and of Theorem A's
`starExtractorSound`, with the compatible table lemma (T′) (`compatTable_success`,
`compatTable_cost`, `compatTable_shape`) in place of star-sharp's. The bridge `eagerTablePosMult`
(star-sharp) gives `PosMult F idx d` for every table in the eager table's support; the slot bounds
give the compatibility hypothesis of (T′).

    ε − d(q+m)ℓ/N = (average over eager tables F of Pr_c[accRun c (F c)]) − d(q+m)ℓ/N
                  ≤ average over F of Pr[the compatible star algorithm on F succeeds]
                  = Pr[the socket extractor succeeds]
                  ≤ Pr[it returns (o, π₂) with ok o and compatible pairs]          ((S′))
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(S′) Soundness of the outputs.** -/
theorem socketExtractorSound (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) : socketExtractorSoundStatement S κ := by
  intro P q o π₂ n h
  rw [support_eq_of_evalDistEq (socketExtractor_evalDistEq S _ P q), mem_support_bind_iff] at h
  obtain ⟨F, hF, h⟩ := h
  rw [support_map, Set.mem_image] at h
  obtain ⟨z, hz, hzeq⟩ := h
  cases hz1 : z.1 with
  | none => simp [outMap, hz1] at hzeq
  | some r =>
    obtain ⟨c, b, rs⟩ := r
    simp only [outMap, hz1, Option.map_some, algOut, Prod.mk.injEq, Option.some.injEq] at hzeq
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hzeq
    obtain ⟨rfl, hacc, hrounds⟩ :=
      run_compatCore_shape F (accRun S) (fun i r => r.idx i) (verRun S) _ hz hz1
    refine ⟨accRun_ok S hacc, fun i => ?_⟩
    obtain ⟨j, hj, hx, hcomp, ha, hidx, hver⟩ := hrounds i
    obtain ⟨j', hj', hbase⟩ := accRun_hT S F c hacc i
    rw [hj] at hj'
    cases hj'
    have hcc : ∀ k, k < j → c k = Function.update c j (rs i).1 k := fun k hk =>
      (Function.update_of_ne (ne_of_lt hk) _ _).symm
    have hi' : (F (Function.update c j (rs i).1)).idx i = some j := by rw [← ha]; exact hidx
    obtain ⟨hstmt, hfm⟩ := eagerTable_stmt_firstMsg_eq S P q hF hcc hj hi'
    beta_reduce
    rw [ha] at hver ⊢
    simp only [verRun, CompactFS.accepts, Bool.and_eq_true, decide_eq_true_eq] at hbase hver
    rw [← hstmt] at hver hfm
    refine ⟨⟨hbase.1, hver.1, hfm, by rw [hbase.2, hver.2]; exact hx.symm⟩, ?_⟩
    rw [hbase.2, hver.2]
    exact hcomp

omit [DecidableEq H] [Inhabited Chal] [DecidableEq Chal] [SampleableType Chal] in
/-- The compatibility hypothesis of (T′) from the slot bounds. -/
theorem compat_bounds {κ : (i : Fin m) → PairSlot Chal} {ℓ : ℕ}
    (hκ : ∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ) :
    ∀ i c, (κ i).compat c c = false ∧
      (Finset.univ.filter fun x => (κ i).compat c x = false).card ≤ ℓ := fun i c =>
  ⟨((hκ i).1 c).1, ((hκ i).1 c).2.trans (hκ i).2⟩

omit [DecidableEq H] [Inhabited Chal] in
/-- The success of the compatible star algorithm on one table with position multiplicity. -/
theorem ctableRun_success (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) {ℓ : ℕ} (hκ : ∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) {d : ℕ}
    (hF : PosMult F (fun i r => r.idx i) d) :
    Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true] -
        (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← outMap S <$> ctableRun S (fun i => (κ i).compat) q F}[r.1.isSome] := by
  have h := compatTable_success F (accRun S) (fun i r => r.idx i) (verRun S)
    (fun i => (κ i).compat) ℓ (compat_bounds hκ) (accRun_hT S F) hF
  have e : Pr{let r ← (compatTable F (accRun S) (fun i r => r.idx i) (verRun S)
        (fun i => (κ i).compat))}[r.1.isSome] =
      Pr{let r ← outMap S <$> ctableRun S (fun i => (κ i).compat) q F}[r.1.isSome] := by
    rw [compatTable_eq]
    simp only [outMap, Functor.map_map, Option.isSome_map]
  rw [← e]
  simpa only [Nat.cast_add] using h

omit [DecidableEq H] [Inhabited Chal] in
/-- The expected count of one compatible table run with position multiplicity. -/
theorem expectedCalls_ctableRun_le (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) {ℓ : ℕ} (hκ : ∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) {d : ℕ}
    (hF : PosMult F (fun i r => r.idx i) d) :
    expectedCalls (outMap S <$> ctableRun S (fun i => (κ i).compat) q F) ≤
      1 + (d * (q + m) * ℓ : ℝ≥0∞) := by
  have h1 := expectedCalls_map_output (fun r => r.map (algOut S))
    (ctableRun S (fun i => (κ i).compat) q F)
  have h2 := expectedCalls_map_output
    (fun r : Option ((Fin (q + m) → Chal) × RunOut m q Out × (Fin m → Chal × RunOut m q Out)) =>
      r.map fun r => (r.1, fun i => (r.2.2 i).2)) (ctableRun S (fun i => (κ i).compat) q F)
  rw [show outMap S = fun z => ((fun r => r.map (algOut S)) z.1, z.2) from rfl, h1, ← h2,
    ← compatTable_eq, ← expRuns_eq_expectedCalls]
  have := compatTable_cost F (accRun S) (fun i r => r.idx i) (verRun S)
    (fun i => (κ i).compat) ℓ (compat_bounds hκ) (accRun_hT S F) hF
  simpa [Nat.cast_add] using this

/-- **(X′) Extraction with compatibility, multiplicity `d`.** -/
theorem socketExtraction (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) (d ℓ : ℕ) : socketExtractionStatement S κ d ℓ := by
  intro hd hκ P q hP
  let : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out) := ⊤
  have hε := posRunFaithful S P q hP
  calc _ = (∫⁻ F, Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true]
          ∂𝒟[fixedTape.eagerTable (posRun S P q)]) -
          (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal := by
        rw [avg_acc_eq S P q, hε]
    _ ≤ ∫⁻ F, (Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true] -
          (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal)
          ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_sub_le _ _ _
    _ ≤ ∫⁻ F, Pr{let r ← outMap S <$> ctableRun S (fun i => (κ i).compat) q F}[r.1.isSome]
          ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun F hF =>
          ctableRun_success S κ hκ q F (eagerTablePosMult S d hd P q F hF))
    _ = Pr{let r ← socketExtractor S (fun i => (κ i).compat) P q}[r.1.isSome] := by
        rw [(socketExtractor_evalDistEq S _ P q).prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
    _ ≤ _ := by
        refine prEvent_mono_of_support _ _ _ fun r hr hsome => ?_
        obtain ⟨⟨o, π₂⟩, hr1⟩ := Option.isSome_iff_exists.mp hsome
        have hmem : (some (o, π₂), r.2) ∈
            support (socketExtractor S (fun i => (κ i).compat) P q) := by
          rw [← hr1]; exact hr
        exact ⟨o, π₂, hr1, socketExtractorSound S κ P q o π₂ r.2 hmem⟩

/-- **(C′) Cost, multiplicity `d`.** -/
theorem socketExtractorCost (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) (d ℓ : ℕ) : socketExtractorCostStatement S κ d ℓ := by
  intro hd hκ P q _
  rw [expRuns_eq_expectedCalls,
    expectedCalls_eq_of_evalDistEq (socketExtractor_evalDistEq S _ P q)]
  let : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out) := ⊤
  rw [expectedCalls_bind]
  calc _ ≤ ∫⁻ _F, (1 + (d * (q + m) * ℓ : ℝ≥0∞)) ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun F hF =>
          expectedCalls_ctableRun_le S κ hκ q F (eagerTablePosMult S d hd P q F hF))
    _ = _ := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-- (X′) at `d = m`. -/
theorem socketExtractionCard (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) (ℓ : ℕ) : socketExtractionCardStatement S κ ℓ :=
  socketExtraction S κ m ℓ (hashMultCard S)

/-- (C′) at `d = m`. -/
theorem socketExtractorCostCard (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) (ℓ : ℕ) : socketExtractorCostCardStatement S κ ℓ :=
  socketExtractorCost S κ m ℓ (hashMultCard S)

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Lift

/-!
# 4.3 (S) Soundness of the star extractor

`starExtractorSound : starExtractorSoundStatement S`. By the lift, every output comes from the
star algorithm on a table `F` in the eager table's support. Its shape (`run_starCore_shape`)
gives an accepted centre `c` (so `ok o` for `o = (F c).out`) and, for each proof `i` at its
position `j`, a rerun `F (update c j x)` with `x ≠ c j` whose proof `i` verifies with `x`. The
Prefix lemma (`eagerTable_stmt_firstMsg_eq`, the vectors `c` and `update c j x` agree below `j`)
gives the same statement and first message, hence the transcript pair.
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(S) Soundness.** -/
theorem starExtractorSound (S : StarSetting m Stmt Proof Commit H Chal Out) :
    starExtractorSoundStatement S := by
  intro P q o π₂ n h
  rw [support_eq_of_evalDistEq (starExtractor_evalDistEq S P q), mem_support_bind_iff] at h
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
      run_starCore_shape F (accRun S) (fun i r => r.idx i) (verRun S) hz hz1
    refine ⟨accRun_ok S hacc, fun i => ?_⟩
    obtain ⟨j, hj, hx, ha, hidx, hver⟩ := hrounds i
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
    exact ⟨hbase.1, hver.1, hfm, by rw [hbase.2, hver.2]; exact hx.symm⟩

end Star

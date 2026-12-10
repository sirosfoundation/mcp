-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousReplayTableCoupling

/-! # Independence of fresh trial cells conditional on earlier replies -/

namespace DeviceBinding.AnonymousEnrollment.ReplayTable
open OracleComp OracleSpec Signing.Table

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {Key Word A : Type} [DecidableEq Key]

/-- Every run which avoids a cell retains its initial entry, even when all
other addresses and continuation choices are adaptive. -/
theorem untouched_of_noQuery (draw : Key → ProbComp Word)
    (P : OracleComp (Spec Key Word) A) (key : Key) (initial : Cache Key Word)
    (avoids : IsQueryBoundP P (fun q => q = .inr key) 0)
    {out : A × Cache Key Word}
    (supported : out ∈ support ((simulateQ (impl draw) P).run initial)) :
    out.2 key = initial key := by
  induction P using OracleComp.inductionOn generalizing initial with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    rw [supported]
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at avoids
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨word, next⟩, step, rest⟩ := supported
    have tail := ih word next (by simpa only [Nat.zero_sub, ite_self] using avoids.2 word) rest
    refine tail.trans ?_
    cases q with
    | inl n =>
      change (word, next) ∈ support ((unifSpec.query n : ProbComp (Fin (n + 1))) >>= fun r =>
        pure (r, initial)) at step
      rw [mem_support_bind_iff] at step
      obtain ⟨coin, _, same⟩ := step
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at same
      rw [same.2]
    | inr k =>
      have different : key ≠ k := fun eq => by
        have impossible := avoids.1.resolve_right (by omega)
        exact impossible (by rw [eq])
      cases hold : initial k with
      | some v =>
        simp only [impl, StateT.run, hold, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at step
        rw [step.2]
      | none =>
        have stepLaw : ((impl draw (.inr k)).run initial) =
            (fun v => (v, Function.update initial k (some v))) <$> draw k := by
          simp only [impl, StateT.run, hold]
          rfl
        rw [stepLaw, support_map] at step
        obtain ⟨v, _, same⟩ := step
        rw [← (Prod.mk.inj same).2, Function.update_of_ne different]

/-- A read of an absent cell has the stated kernel conditional on the
complete prior state. The cell may be selected using the retained output
and its address is saved alongside the actual reply. -/
theorem readFreshAfter (draw : Key → ProbComp Word)
    (P : OracleComp (Spec Key Word) A) (selected : A → Key) (initial : Cache Key Word)
    (fresh : ∀ z ∈ support ((simulateQ (impl draw) P).run initial), z.2 (selected z.1) = none) :
    (simulateQ (impl draw) (do
      let a ← P
      let v ← (Spec Key Word).query (.inr (selected a))
      pure (a, v))).run initial =ᵈ
        (do
          let z ← (simulateQ (impl draw) P).run initial
          (fun v => ((z.1, v), Function.update z.2 (selected z.1) (some v))) <$> draw (selected z.1)) := by
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  apply EvalDistEq.bind_congr_of_support
  rintro ⟨a, table⟩ supported
  have miss : table (selected a) = none := fresh (a, table) supported
  have law : ((impl draw (.inr (selected a))).run table) =
      (fun v => (v, Function.update table (selected a) (some v))) <$> draw (selected a) := by
    simp only [impl, StateT.run, miss]
    rfl
  rw [law, bind_map_left, map_eq_bind_pure_comp]
  rfl

/-- The first read of a fresh trial key is independent uniform randomness
even joint with the original output and all previously initialized cells. -/
theorem readUniformTrialAfter [SampleableType Word] (P : OracleComp (Spec Key Word) A)
    (key : Key) (initial : Cache Key Word) (empty : initial key = none)
    (avoids : IsQueryBoundP P (fun q => q = .inr key) 0) :
    (simulateQ (impl (fun _ => $ᵗ Word)) (do
      let a ← P
      let v ← (Spec Key Word).query (.inr key)
      pure (a, v))).run initial =ᵈ
        (do
          let z ← (simulateQ (impl (fun _ => $ᵗ Word)) P).run initial
          (fun v => ((z.1, v), Function.update z.2 key (some v))) <$> ($ᵗ Word)) :=
  readFreshAfter (fun _ => $ᵗ Word) P (fun _ => key) initial (fun _ hz =>
    (untouched_of_noQuery (fun _ => $ᵗ Word) P key initial avoids hz).trans empty)

omit [DecidableEq Key] in
/-- An encoded run uses only its image. This supplies zero calls at a
specific reserved cell from any Base or other-trial prefix. -/
theorem embedProgram_avoids_cell {Physical : Type} [DecidableEq Physical]
    (encode : Key ↪ Physical) (P : OracleComp (Spec Key Word) A) (key : Physical)
    (disjoint : ∀ k, encode k ≠ key) :
    IsQueryBoundP (embedProgram encode P) (fun q => q = .inr key) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp [embedProgram]
  | query_bind q cont ih =>
    simp only [embedProgram, simulateQ_bind, simulateQ_spec_query] at ih ⊢
    have free : IsQueryBoundP (embedStep (Word := Word) encode q) (fun t => t = .inr key) 0 := by
      cases q with
      | inl _ => exact (isQueryBoundP_query_iff _ _ 0).2 (by simp)
      | inr k => exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [disjoint])
    exact isQueryBoundP_bind free fun r _ => ih r

theorem baseTag_avoids_trial (P : OracleComp (Spec Key Word) A) (trial : Nat) (k : Key) :
    IsQueryBoundP (embedProgram baseTag P) (fun q => q = .inr (trial + 1, k)) 0 := by
  apply embedProgram_avoids_cell
  intro j eq
  have tag : 0 = trial + 1 := congrArg Prod.fst eq
  omega

theorem trialTag_avoids_other (P : OracleComp (Spec Key Word) A)
    (trial other : Nat) (different : trial ≠ other) (selected k : Key) :
    IsQueryBoundP (embedProgram (trialTag trial selected) P) (fun q => q = .inr (other + 1, k)) 0 := by
  apply embedProgram_avoids_cell
  intro j eq
  have tags : (if j = selected then trial + 1 else 0) = other + 1 := congrArg Prod.fst eq
  by_cases same : j = selected
  · rw [ite_eq_left same] at tags
    exact different (Nat.add_right_cancel tags)
  · rw [ite_eq_right same] at tags
    omega

omit [DecidableEq Key] in
/-- Apply a phase tag and then the physical byte encoding, or use their
composite embedding directly. This operational identity includes coins. -/
theorem embedProgram_comp {Middle Physical : Type}
    (first : Key ↪ Middle) (second : Middle ↪ Physical) (P : OracleComp (Spec Key Word) A) :
    embedProgram second (embedProgram first P) = embedProgram (first.trans second) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp [embedProgram]
  | query_bind q cont ih =>
    have step : simulateQ (embedStep (Word := Word) second) (embedStep first q) =
        embedStep (first.trans second) q := by
      cases q with
      | inl _ => simp only [embedStep, simulateQ_spec_query]
      | inr _ =>
        simp only [embedStep, simulateQ_spec_query]
        rfl
    simp only [embedProgram, simulateQ_bind, simulateQ_spec_query, step] at ih ⊢
    exact bind_congr fun reply => ih reply

/-- A second lookup of a cell already initialized by the preceding read
returns the same word and leaves the table unchanged. -/
theorem repeatedCell (draw : Key → ProbComp Word) (key : Key) (initial : Cache Key Word) :
    (simulateQ (impl draw) (do
      let a ← (Spec Key Word).query (.inr key)
      let b ← (Spec Key Word).query (.inr key)
      pure (a, b))).run initial =
    (fun z => ((z.1, z.1), z.2)) <$> ((impl draw (.inr key)).run initial) := by
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  cases stored : initial key with
  | some word =>
    simp only [impl, StateT.run, stored, pure_bind, map_pure]
  | none =>
    have read : ((impl draw (.inr key)).run initial) =
        (fun v => (v, Function.update initial key (some v))) <$> draw key := by
      simp only [impl, StateT.run, stored]
      rfl
    rw [read, bind_map_left, Functor.map_map, map_eq_bind_pure_comp]
    exact bind_congr fun v => by simp [impl, StateT.run]

end DeviceBinding.AnonymousEnrollment.ReplayTable

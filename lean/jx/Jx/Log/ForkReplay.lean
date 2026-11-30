/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
SPDX-License-Identifier: Apache-2.0

Modified by The SIROS Foundation, 2026: the decomposition of the two logs of a successful
`forkReplay` from the proof of `FiatShamir.Fork.runTrace_target_eq_of_mem_forkReplay`
(VCVio/CryptoFoundations/FiatShamir/Sigma/Fork.lean, VCV-io v4.31.0) stated for any computation
on the wrapped oracle (`forkReplay_success_split`); the case analysis of the private
`cf_eq_of_mem_support_forkReplay` (VCVio/CryptoFoundations/ReplayFork.lean, v4.31.0) for the
first output (`forkReplayWithTraceValue_fst_eq`); the rewriting of the fork-point probability as
a sum from the proof of `FiatShamir.Fork.replayForkingBound` (`sum_probOutput_some_eq`); and a
new lemma `replayFirstRun_forkReplay_prefix`.
-/
import Jx.Log.Bind
import VCVio.CryptoFoundations.FiatShamir.Sigma.Fork

/-!
# 3.2 Logged runs of a replay fork

* `forkReplayWithTraceValue_fst_eq`: a success of the replayed second run returns the first run's
  output as its first component.
* `replayFirstRun_forkReplay_prefix`: in a logged run of `forkReplay main …` that succeeds with
  `(x₁, x₂)`, the log starts with a logged run of `main` with output `x₁`.
* `forkReplay_success_split`: a success `(x₁, x₂)` of `forkReplay` on the wrapped oracle comes from
  two logged runs whose logs are `p ++ ⟨Sum.inr (), vᵢ⟩ :: restᵢ` with the same prefix `p`, `s`
  challenge queries in `p` (`s` the common fork index) and `v₁ ≠ v₂`.
* `sum_probOutput_some_eq`: `∑ s, Pr[= some s | cf <$> mx] = Pr[(cf x).isSome | mx]`.
-/

open OracleComp OracleSpec

namespace Jx.Log

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}

/-- A success of `forkReplayWithTraceValue` has the first run's output first. -/
theorem forkReplayWithTraceValue_fst_eq [spec.DecidableEq] (main : OracleComp spec α)
    (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1))) (first : α × QueryLog spec)
    (u : spec.Range i) {x₁ x₂ : α}
    (h : some (x₁, x₂) ∈ support (forkReplayWithTraceValue main qb i cf first u)) :
    x₁ = first.1 := by
  simp only [forkReplayWithTraceValue] at h
  rcases hcf : cf first.1 with _ | s
  · simp_all
  · simp only [hcf] at h
    rcases hq : QueryLog.getQueryValue? first.2 i ↑s with _ | logged
    · simp_all
    · simp only [hq] at h
      split_ifs at h with heq
      · simp_all
      · rw [mem_support_bind_iff] at h
        obtain ⟨z, -, h⟩ := h
        split_ifs at h with hbad hcf₂ <;> simp_all

/-- In a logged run of `forkReplay main …` that succeeds with `(x₁, x₂)`, the log starts with a
logged run of `main` with output `x₁`. -/
theorem replayFirstRun_forkReplay_prefix [spec.DecidableEq] [∀ j, SampleableType (spec.Range j)]
    [unifSpec ⊂ₒ spec] (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) {x₁ x₂ : α} {log : QueryLog spec}
    (h : (some (x₁, x₂), log) ∈ support (replayFirstRun (forkReplay main qb i cf))) :
    ∃ L R, (x₁, L) ∈ support (replayFirstRun main) ∧ log = L ++ R := by
  unfold forkReplay at h
  obtain ⟨first, log₁, log₂, h₁, h₂, rfl⟩ := mem_support_replayFirstRun_bind _ _ h
  obtain ⟨x, L⟩ := first
  have hL : L = log₁ := log_eq_of_mem_replayFirstRun_replayFirstRun main h₁
  subst hL
  refine ⟨L, log₂, ?_, rfl⟩
  have hfirst : (x, L) ∈ support (replayFirstRun main) :=
    mem_support_of_mem_replayFirstRun _ h₁
  have hr := mem_support_of_mem_replayFirstRun _ h₂
  simp only at hr
  rcases hcf : cf x with _ | s
  · simp [hcf] at hr
  · simp only [hcf, mem_support_bind_iff] at hr
    obtain ⟨u, -, hr⟩ := hr
    have := forkReplayWithTraceValue_fst_eq main qb i cf (x, L) u hr
    simp only at this
    rw [this]; exact hfirst

variable {Chal : Type}

/-- **The two logs of a successful replay fork** on the wrapped oracle. -/
theorem forkReplay_success_split [DecidableEq Chal] [SampleableType Chal] [Fintype Chal]
    [Inhabited Chal] (main : OracleComp (FiatShamir.Fork.wrappedSpec Chal) α)
    (qb : ℕ ⊕ Unit → ℕ) (cf : α → Option (Fin (qb (Sum.inr ()) + 1))) {x₁ x₂ : α}
    (hsup : some (x₁, x₂) ∈ support (forkReplay main qb (Sum.inr ()) cf)) :
    letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
    ∃ (log₁ log₂ : QueryLog (FiatShamir.Fork.wrappedSpec Chal)) (s : Fin (qb (Sum.inr ()) + 1))
      (p rest₁ rest₂ : QueryLog (FiatShamir.Fork.wrappedSpec Chal)) (v₁ v₂ : Chal),
      (x₁, log₁) ∈ support (replayFirstRun main) ∧ (x₂, log₂) ∈ support (replayFirstRun main) ∧
      cf x₁ = some s ∧ cf x₂ = some s ∧
      log₁ = p ++ (⟨Sum.inr (), v₁⟩ :: rest₁) ∧ log₂ = p ++ (⟨Sum.inr (), v₂⟩ :: rest₂) ∧
      p.countQ (· = Sum.inr ()) = s ∧ v₁ ≠ v₂ := by
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  obtain ⟨log₁, log₂, s, hx₁, hx₂, hcf₁, hcf₂, hneq, replacement, st, hz, hlog₂,
    _hmismatch, hfork, _hprefix⟩ := forkReplay_success_log_props
      (main := main) (qb := qb) (i := Sum.inr ()) (cf := cf) hsup
  have htrace_eq : st.trace = log₁ :=
    replayRunWithTraceValue_trace_eq
      (main := main) (i := Sum.inr ())
      (trace := log₁) (forkQuery := (↑s : ℕ)) (replacement := replacement) hz
  have hforkq : st.forkQuery = (↑s : ℕ) :=
    replayRunWithTraceValue_forkQuery_eq
      (main := main) (i := Sum.inr ())
      (trace := log₁) (forkQuery := (↑s : ℕ)) (replacement := replacement) hz
  obtain ⟨hcur_pos, htrace_in, hobs_in⟩ :=
    replayRunWithTraceValue_forkConsumed_imp_last_input
      (main := main) (i := Sum.inr ())
      (trace := log₁) (forkQuery := (↑s : ℕ)) (replacement := replacement) hz hfork
  change 0 < st.cursor at hcur_pos
  change QueryLog.inputAt? st.trace (st.cursor - 1) = some (Sum.inr ()) at htrace_in
  change QueryLog.inputAt? st.observed (st.cursor - 1) = some (Sum.inr ()) at hobs_in
  rw [htrace_eq] at htrace_in
  rw [hlog₂] at hobs_in
  have hInv := replayRunWithTraceValue_preservesPrefixInvariant
    (main := main) (i := Sum.inr ())
    (trace := log₁) (forkQuery := (↑s : ℕ)) (replacement := replacement) hz
  have hcur_trace : st.cursor ≤ log₁.length := by rw [← htrace_eq]; exact hInv.1
  have hcur_obs : st.cursor ≤ log₂.length := by rw [← hlog₂]; exact hInv.2.1
  have hc1_lt_t : st.cursor - 1 < log₁.length := by omega
  have hc1_lt_o : st.cursor - 1 < log₂.length := by omega
  have hcount_obs :=
    replayRunWithTraceValue_forkConsumed_imp_prefix_count
      (main := main) (i := Sum.inr ())
      (trace := log₁) (forkQuery := (↑s : ℕ)) (replacement := replacement) hz hfork
  change (QueryLog.getQ (st.observed.take (st.cursor - 1))
    (· = Sum.inr ())).length = st.forkQuery at hcount_obs
  rw [hforkq, hlog₂] at hcount_obs
  have htake_len₁ : (log₁.take (st.cursor - 1)).length = st.cursor - 1 :=
    List.length_take_of_le (by omega)
  have htake_len₂ : (log₂.take (st.cursor - 1)).length = st.cursor - 1 :=
    List.length_take_of_le (by omega)
  have hprefix_val : log₁.take (st.cursor - 1) = log₂.take (st.cursor - 1) := by
    apply List.ext_getElem?
    intro n
    by_cases hn : n < st.cursor - 1
    · have hgetEq : st.observed[n]? = st.trace[n]? :=
        replayRunWithTraceValue_prefix_getElem?_eq
          (main := main) (i := Sum.inr ())
          (trace := log₁) (forkQuery := (↑s : ℕ)) (replacement := replacement) hz
          (n := n) (by rw [if_pos hfork]; exact hn)
      rw [hlog₂, htrace_eq] at hgetEq
      have hn_t : n < log₁.length := by omega
      have hn_o : n < log₂.length := by omega
      have hlen₁ : n < (log₁.take (st.cursor - 1)).length := by rw [htake_len₁]; exact hn
      have hlen₂ : n < (log₂.take (st.cursor - 1)).length := by rw [htake_len₂]; exact hn
      rw [List.getElem?_eq_getElem hlen₁, List.getElem?_eq_getElem hlen₂,
        List.getElem_take, List.getElem_take,
        ← List.getElem?_eq_getElem hn_t, ← List.getElem?_eq_getElem hn_o]
      exact hgetEq.symm
    · push Not at hn
      have hlen₁ : (log₁.take (st.cursor - 1)).length ≤ n := by rw [htake_len₁]; exact hn
      have hlen₂ : (log₂.take (st.cursor - 1)).length ≤ n := by rw [htake_len₂]; exact hn
      rw [List.getElem?_eq_none hlen₁, List.getElem?_eq_none hlen₂]
  have entry_inr : ∀ (L : (FiatShamir.Fork.wrappedSpec Chal).QueryLog) (hlt : st.cursor - 1 < L.length),
      QueryLog.inputAt? L (st.cursor - 1) = some (Sum.inr ()) →
      ∃ v : Chal, L[st.cursor - 1]'hlt =
        (⟨Sum.inr (), v⟩ : (i : ℕ ⊕ Unit) × (FiatShamir.Fork.wrappedSpec Chal).Range i) := by
    intro L hlt hin
    rw [QueryLog.inputAt?, List.getElem?_eq_getElem hlt] at hin
    rcases hsig : L[st.cursor - 1]'hlt with ⟨i, v⟩
    rw [hsig] at hin
    cases i with
    | inl n => simp at hin
    | inr u => cases u; exact ⟨v, rfl⟩
  obtain ⟨v₁, hv₁⟩ := entry_inr log₁ hc1_lt_t htrace_in
  obtain ⟨v₂, hv₂⟩ := entry_inr log₂ hc1_lt_o hobs_in
  have hcsub : st.cursor - 1 + 1 = st.cursor := by omega
  have decomp : ∀ (L : (FiatShamir.Fork.wrappedSpec Chal).QueryLog) (hlt : st.cursor - 1 < L.length) (v : Chal),
      L[st.cursor - 1]'hlt =
        (⟨Sum.inr (), v⟩ : (i : ℕ ⊕ Unit) × (FiatShamir.Fork.wrappedSpec Chal).Range i) →
      L = L.take (st.cursor - 1) ++ (⟨Sum.inr (), v⟩ :: L.drop st.cursor) := by
    intro L hlt v hv
    conv_lhs => rw [← List.take_append_drop (st.cursor - 1) L,
      List.drop_eq_getElem_cons hlt, hcsub, hv]
  have hdec₁ := decomp log₁ hc1_lt_t v₁ hv₁
  have hdec₂ : log₂ = log₁.take (st.cursor - 1) ++
      (⟨Sum.inr (), v₂⟩ :: log₂.drop st.cursor) := by
    rw [hprefix_val]; exact decomp log₂ hc1_lt_o v₂ hv₂
  have hpref_count :
      QueryLog.countQ (log₁.take (st.cursor - 1)) (· = Sum.inr ()) = (↑s : ℕ) := by
    unfold QueryLog.countQ
    rw [hprefix_val]
    exact hcount_obs
  have hv₁' : QueryLog.getQueryValue? log₁ (Sum.inr ()) s = some v₁ := by
    rw [hdec₁]
    convert getQueryValue?_split (log₁.take (st.cursor - 1)) (log₁.drop st.cursor)
      (Sum.inr ()) v₁ using 2
    all_goals first | exact hpref_count.symm | rfl
  have hv₂' : QueryLog.getQueryValue? log₂ (Sum.inr ()) s = some v₂ := by
    rw [hdec₂]
    convert getQueryValue?_split (log₁.take (st.cursor - 1)) (log₂.drop st.cursor)
      (Sum.inr ()) v₂ using 2
    all_goals first | exact hpref_count.symm | rfl
  refine ⟨log₁, log₂, s, log₁.take (st.cursor - 1), log₁.drop st.cursor, log₂.drop st.cursor,
    v₁, v₂, hx₁, hx₂, hcf₁, hcf₂, hdec₁, hdec₂, hpref_count, ?_⟩
  intro hv
  apply hneq
  rw [hv₁', hv₂', hv]

/-- The fork-point probability as a sum over fork indices. -/
theorem sum_probOutput_some_eq [IsUniformSpec spec] {n : ℕ} (mx : OracleComp spec α)
    (cf : α → Option (Fin n)) :
    ∑ s, Pr[= some s | cf <$> mx] = Pr[fun x => (cf x).isSome | mx] := by
  rw [show (fun x => (cf x).isSome = true) =
      (fun x : _ => (Option.isSome x = true)) ∘ cf from rfl,
    ← probEvent_map (q := fun r => Option.isSome r = true),
    probEvent_eq_tsum_ite, tsum_option _ ENNReal.summable]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
    zero_add]
  rw [tsum_fintype]

end Jx.Log

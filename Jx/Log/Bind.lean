-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import VCVio.CryptoFoundations.ReplayFork

/-!
# 3.1 Logged runs of a bind; query logs

`replayFirstRun` (the logged run that `forkReplay` forks) is VCV-io's `withQueryLog`, so the
logged run of `mx >>= f` is a logged run of `mx` followed by one of `f a`, logs concatenated
(`mem_support_replayFirstRun_bind`, from `withQueryLog_bind`), and logging a logged run records
the inner log (`withQueryLog_self_log_eq`). Helpers on logs: the `n`-th answer to `i` of `L ++ R`
is that of `L` when `L` has more than `n` (`getQueryValue?_append_of_lt`); the answer after a
prefix `p` (`getQueryValue?_split`); and a prefix `L` of `p ++ e :: rest` with more `i`-queries
than `p` extends `p ++ [e]` (`eq_append_cons_of_countQ_lt`).
-/

open OracleComp OracleSpec

namespace Jx.Log

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}

/-- `replayFirstRun` is VCV-io's `withQueryLog`. -/
theorem replayFirstRun_eq_withQueryLog (main : OracleComp spec α) :
    replayFirstRun main = main.withQueryLog := rfl

/-- The logged run of a bind. -/
theorem mem_support_replayFirstRun_bind (mx : OracleComp spec α) (f : α → OracleComp spec β)
    {b : β} {log : QueryLog spec} (h : (b, log) ∈ support (replayFirstRun (mx >>= f))) :
    ∃ a log₁ log₂, (a, log₁) ∈ support (replayFirstRun mx) ∧
      (b, log₂) ∈ support (replayFirstRun (f a)) ∧ log = log₁ ++ log₂ := by
  rw [replayFirstRun_eq_withQueryLog, withQueryLog_bind, mem_support_bind_iff] at h
  obtain ⟨⟨a, log₁⟩, h₁, h₂⟩ := h
  rw [support_map] at h₂
  obtain ⟨⟨b', log₂⟩, h₂, heq⟩ := h₂
  simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨a, log₁, log₂, h₁, h₂, rfl⟩

/-- Logging a logged run records the inner log. -/
theorem log_eq_of_mem_replayFirstRun_replayFirstRun (main : OracleComp spec α) {x : α}
    {l₁ l₂ : QueryLog spec} (h : ((x, l₁), l₂) ∈ support (replayFirstRun (replayFirstRun main))) :
    l₁ = l₂ :=
  withQueryLog_self_log_eq main h

/-- The output of a logged run is an output of the run. -/
theorem mem_support_of_mem_replayFirstRun (main : OracleComp spec α) {x : α}
    {log : QueryLog spec} (h : (x, log) ∈ support (replayFirstRun main)) :
    x ∈ support main := by
  have hx : x ∈ support (Prod.fst <$> replayFirstRun main) := by
    rw [support_map]; exact ⟨(x, log), h, rfl⟩
  rwa [fst_map_replayFirstRun] at hx

/-- The `n`-th answer to `i` of `L ++ R` is that of `L` when `L` has more than `n` `i`-queries. -/
theorem getQueryValue?_append_of_lt [spec.DecidableEq] (L R : QueryLog spec) (i : ι) (n : ℕ)
    (h : n < L.countQ (· = i)) :
    QueryLog.getQueryValue? (L ++ R) i n = QueryLog.getQueryValue? L i n := by
  unfold QueryLog.getQueryValue?
  rw [QueryLog.getQ_append, List.getElem?_append_left h]

/-- The answer to the `i`-query that follows a prefix `p`. -/
theorem getQueryValue?_split [spec.DecidableEq] (p rest : QueryLog spec) (i : ι)
    (v : spec.Range i) :
    QueryLog.getQueryValue? (p ++ ⟨i, v⟩ :: rest) i (p.countQ (· = i)) = some v := by
  apply QueryLog.getQueryValue?_eq_some_of_getQ_getElem?
  rw [QueryLog.getQ_append, QueryLog.getQ_cons]
  simp [QueryLog.countQ]

/-- A prefix `L` of `p ++ e :: rest` with more `i`-queries than `p` extends `p ++ [e]`. -/
theorem eq_append_cons_of_countQ_lt [spec.DecidableEq] (p rest L R : QueryLog spec)
    (e : (t : ι) × spec.Range t) (i : ι)
    (h : p ++ e :: rest = L ++ R) (hc : p.countQ (· = i) < L.countQ (· = i)) :
    ∃ rest', L = p ++ e :: rest' := by
  have hp : p ++ [e] <+: L ++ R := ⟨rest, by rw [← h]; simp⟩
  have hL : L <+: L ++ R := List.prefix_append L R
  by_cases hlen : p.length + 1 ≤ L.length
  · obtain ⟨rest', hr⟩ := List.prefix_of_prefix_length_le hp hL (by simpa using hlen)
    exact ⟨rest', by rw [← hr]; simp⟩
  · exfalso
    have hpL : L <+: p := List.prefix_of_prefix_length_le hL ⟨e :: rest, h⟩ (by omega)
    obtain ⟨t, ht⟩ := hpL
    have hcount := QueryLog.countQ_append L t (· = i)
    rw [ht] at hcount
    omega

end Jx.Log

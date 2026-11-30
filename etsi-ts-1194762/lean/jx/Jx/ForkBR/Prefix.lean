-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.ForkBR.Reach

/-!
# 3.6 The second fork: the forked first runs share their live log up to the `R` fork point

A success `(r₁, r₂)` of `forkBR` comes from two logged runs of `forkB` whose logs are
`p ++ ⟨Sum.inr (), vᵢ⟩ :: restᵢ` with `s = countQ p` and `v₁ ≠ v₂`
(`Log.forkReplay_success_split`), and `rIndex rᵢ = some s`, so `r₁ = some (x₁, x₂)`,
`r₂ = some (y₁, y₂)` with the `R` input of `x₁` (`y₁`) at position `s` of its live log
(`rIndex_eq_some`). Each logged `forkB` run starts with a logged `runJ` run `Lᵢ` with output `x₁`
(`y₁`) (`Log.replayFirstRun_forkReplay_prefix`), which has more than `s` challenge queries
(VCV-io's `runTrace_queryLog_length_eq`); so `Lᵢ = p ++ ⟨Sum.inr (), vᵢ⟩ :: restᵢ'`
(`Log.eq_append_cons_of_countQ_lt`), and VCV-io's `runTrace_queryLog_take_eq` gives
`x₁.queryLog.take (s + 1) = y₁.queryLog.take (s + 1)` (**`forkBR_prefix`**).
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal]

/-- A logged run `(r, log)` of `forkB` with `rIndex r = some s`, when `log = p ++ e :: rest` with
`countQ p = s`, starts with a logged run `p ++ e :: rest'` of `runJ` whose output is the first
trace of `r`. -/
theorem forkB_log_split (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ)
    {x₁ x₂ : JTrace StmtB CommitB StmtR CommitR Chal Out}
    {log p rest : QueryLog (FiatShamir.Fork.wrappedSpec Chal)} {v : Chal}
    (hr : (some (x₁, x₂), log) ∈ support (replayFirstRun (forkB S P qH)))
    (hlog : log = p ++ (⟨Sum.inr (), v⟩ :: rest))
    (hlt : p.countQ (· = Sum.inr ()) < x₁.queryLog.length) :
    ∃ rest', (x₁, p ++ (⟨Sum.inr (), v⟩ :: rest')) ∈ support (replayFirstRun (runJ S P)) := by
  obtain ⟨L, R, hL, hLR⟩ := Log.replayFirstRun_forkReplay_prefix (runJ S P) (qb qH) (Sum.inr ())
    (jForkPoint qH) hr
  have hlen := FiatShamir.Fork.runTrace_queryLog_length_eq (jointSigma S) unitRel Unit
    (jointAdv S P) () hL
  obtain ⟨rest', hrest'⟩ := Log.eq_append_cons_of_countQ_lt p rest L R _ (Sum.inr ())
    (hlog.symm.trans hLR) (by
      unfold QueryLog.countQ at hlen hlt ⊢
      have h' := hlen ▸ hlt
      convert h' using 3)
  exact ⟨rest', hrest' ▸ hL⟩

variable [Fintype Chal]

/-- **The prefix property of the second fork.** -/
theorem forkBR_prefix (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ)
    {r₁ r₂ : Option (JTrace StmtB CommitB StmtR CommitR Chal Out ×
      JTrace StmtB CommitB StmtR CommitR Chal Out)}
    (h : some (r₁, r₂) ∈ support (forkBR S P qH)) :
    ∃ (x₁ x₂ y₁ y₂ : JTrace StmtB CommitB StmtR CommitR Chal Out) (s : ℕ)
      (L₁ L₂ : QueryLog (FiatShamir.Fork.wrappedSpec Chal)) (v₁ v₂ : Chal),
      r₁ = some (x₁, x₂) ∧ r₂ = some (y₁, y₂) ∧
      r₁ ∈ support (forkB S P qH) ∧ r₂ ∈ support (forkB S P qH) ∧
      (x₁, L₁) ∈ support (replayFirstRun (runJ S P)) ∧
      (y₁, L₂) ∈ support (replayFirstRun (runJ S P)) ∧
      s < x₁.queryLog.length ∧ s < y₁.queryLog.length ∧
      x₁.queryLog[s]? = some ((), S.hashR x₁.forgery.2.2.1) ∧
      y₁.queryLog[s]? = some ((), S.hashR y₁.forgery.2.2.1) ∧
      x₁.queryLog.take (s + 1) = y₁.queryLog.take (s + 1) ∧
      QueryLog.getQueryValue? L₁ (Sum.inr ()) s = some v₁ ∧
      QueryLog.getQueryValue? L₂ (Sum.inr ()) s = some v₂ ∧ v₁ ≠ v₂ := by
  obtain ⟨log₁, log₂, s, p, rest₁, rest₂, v₁, v₂, hr₁, hr₂, hs₁, hs₂, hlog₁, hlog₂, hcount, hv⟩ :=
    Log.forkReplay_success_split (forkB S P qH) (qb qH) (rIndex S qH) h
  obtain ⟨x₁, x₂, rfl, hlt₁, hget₁⟩ := rIndex_eq_some S hs₁
  obtain ⟨y₁, y₂, rfl, hlt₂, hget₂⟩ := rIndex_eq_some S hs₂
  obtain ⟨rest₁', hL₁⟩ := forkB_log_split S P qH hr₁ hlog₁ (hcount ▸ hlt₁)
  obtain ⟨rest₂', hL₂⟩ := forkB_log_split S P qH hr₂ hlog₂ (hcount ▸ hlt₂)
  have htake := FiatShamir.Fork.runTrace_queryLog_take_eq (jointSigma S) unitRel Unit
    (jointAdv S P) () hL₁ hL₂ p rfl rfl
  rw [hcount] at htake
  refine ⟨x₁, x₂, y₁, y₂, s, _, _, v₁, v₂, rfl, rfl,
    Log.mem_support_of_mem_replayFirstRun _ hr₁, Log.mem_support_of_mem_replayFirstRun _ hr₂,
    hL₁, hL₂, hlt₁, hlt₂, hget₁, hget₂, htake, ?_, ?_, hv⟩
  · rw [← hcount]; exact Log.getQueryValue?_split p rest₁' (Sum.inr ()) v₁
  · rw [← hcount]; exact Log.getQueryValue?_split p rest₂' (Sum.inr ()) v₂

end Jx

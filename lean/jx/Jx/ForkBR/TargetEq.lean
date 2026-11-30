-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.ForkBR.Prefix

/-!
# 3.7 The second fork: same `R` input, different `R` challenges

From the prefix property (`forkBR_prefix`): position `s` of the two first traces' live logs is the
same entry, the `R` verifier input of each one's output, so the two outputs have the same `R` hash
input. The cached challenge at position `s` is the `s`-th answer of the respective outer log
(VCV-io's `runTrace_cache_outer_lockstep`), `v₁` and `v₂`, which differ; and the cached challenge
of the `R` input is the trace's `R` challenge (`runJ_facts`). So the two `R` challenges differ
(**`forkBR_target`**).
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal] [Fintype Chal]

omit [Fintype Chal] in
/-- The cached challenge at the `R` input of a logged trace of `runJ` is the `s`-th answer of its
outer log, `s` the position of the `R` input. -/
theorem rChal_eq_logged (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out)
    {x : JTrace StmtB CommitB StmtR CommitR Chal Out}
    {L : QueryLog (FiatShamir.Fork.wrappedSpec Chal)}
    (hL : (x, L) ∈ support (replayFirstRun (runJ S P))) {s : ℕ} (hlt : s < x.queryLog.length)
    (hget : x.queryLog[s]? = some ((), S.hashR x.forgery.2.2.1)) {v : Chal}
    (hval : QueryLog.getQueryValue? L (Sum.inr ()) s = some v) : x.forgery.2.2.2 = v := by
  obtain ⟨ω, hc, hl⟩ := FiatShamir.Fork.runTrace_cache_outer_lockstep (jointSigma S) unitRel Unit
    (jointAdv S P) () hL s hlt
  have hq : x.queryLog[s]'hlt = ((), S.hashR x.forgery.2.2.1) := by
    rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
  rw [hq] at hc
  obtain ⟨-, -, hR, -⟩ := runJ_facts S P (Log.mem_support_of_mem_replayFirstRun _ hL)
  rw [hR] at hc
  rw [hval] at hl
  exact (Option.some.inj hc).trans (Option.some.inj hl).symm

/-- **Same `R` input, different `R` challenges.** -/
theorem forkBR_target (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ)
    {r₁ r₂ : Option (JTrace StmtB CommitB StmtR CommitR Chal Out ×
      JTrace StmtB CommitB StmtR CommitR Chal Out)}
    (h : some (r₁, r₂) ∈ support (forkBR S P qH)) :
    ∃ x₁ x₂ y₁ y₂, r₁ = some (x₁, x₂) ∧ r₂ = some (y₁, y₂) ∧
      r₁ ∈ support (forkB S P qH) ∧ r₂ ∈ support (forkB S P qH) ∧
      S.hashR y₁.forgery.2.2.1 = S.hashR x₁.forgery.2.2.1 ∧
      x₁.forgery.2.2.2 ≠ y₁.forgery.2.2.2 := by
  obtain ⟨x₁, x₂, y₁, y₂, s, L₁, L₂, v₁, v₂, rfl, rfl, hr₁, hr₂, hL₁, hL₂, hlt₁, hlt₂, hget₁,
    hget₂, htake, hval₁, hval₂, hv⟩ := forkBR_prefix S P qH h
  have heq : x₁.queryLog[s]? = y₁.queryLog[s]? := by
    rw [← List.getElem?_take_of_lt (Nat.lt_succ_self s), htake,
      List.getElem?_take_of_lt (Nat.lt_succ_self s)]
  rw [hget₁, hget₂] at heq
  have hR : S.hashR x₁.forgery.2.2.1 = S.hashR y₁.forgery.2.2.1 :=
    (Prod.mk.inj (Option.some.inj heq)).2
  have hω₁ := rChal_eq_logged S P hL₁ hlt₁ hget₁ hval₁
  have hω₂ := rChal_eq_logged S P hL₂ hlt₂ hget₂ hval₂
  refine ⟨x₁, x₂, y₁, y₂, rfl, rfl, hr₁, hr₂, hR.symm, ?_⟩
  rw [hω₁, hω₂]; exact hv

end Jx

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.ForkB.Bound

/-!
# 2.3 The first fork: soundness

A success `(x₁, x₂)` of `forkB` (VCV-io's `forkReplay_success_log_props`) consists of two traces
of `runJ` with the same fork point `s`, whose outer logs differ at the `s`-th challenge query.
Both are verified (`forkPoint` is defined), so with `oᵢ` the outputs, `accepts oᵢ ωᵢ ωRᵢ` holds
with `ωᵢ` the cached challenge of the `B` input (`runJ_facts`). The two targets `((), hashB oᵢ)`
are equal (`runTrace_target_eq_of_mem_forkReplay`), so the `B` statements and first messages are
equal. The `s`-th entry of each live log is the target, and its cached challenge is the `s`-th
answer of the outer log (`runTrace_cache_outer_lockstep`), so `ω₁ ≠ ω₂`: the challenges of the
two `B` proofs differ (**`forkBSound`**, `forkBSoundStatement`).
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal]

/-- A first-run trace of a logged run of `runJ` is a trace of `runJ`. -/
theorem mem_support_runJ_of_replayFirstRun
    (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out)
    {x : JTrace StmtB CommitB StmtR CommitR Chal Out}
    {log : QueryLog (FiatShamir.Fork.wrappedSpec Chal)}
    (h : (x, log) ∈ support (replayFirstRun (runJ S P))) : x ∈ support (runJ S P) := by
  have hx : x ∈ support (Prod.fst <$> replayFirstRun (runJ S P)) := by
    rw [support_map]; exact ⟨(x, log), h, rfl⟩
  rwa [fst_map_replayFirstRun] at hx

/-- The cached challenge of the fork target of a logged trace is the fork-point answer of its
outer log. -/
theorem cached_target_eq_logged (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ)
    {x : JTrace StmtB CommitB StmtR CommitR Chal Out}
    {log : QueryLog (FiatShamir.Fork.wrappedSpec Chal)}
    (h : (x, log) ∈ support (replayFirstRun (runJ S P))) {s : Fin (qH + 1)}
    (hs : jForkPoint qH x = some s) :
    ∃ ω, x.roCache x.target = some ω ∧
      QueryLog.getQueryValue? log (Sum.inr ()) s = some ω := by
  have htgt := FiatShamir.Fork.forkPoint_getElem?_eq_some_target Unit hs
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp htgt
  obtain ⟨ω, hc, hl⟩ := FiatShamir.Fork.runTrace_cache_outer_lockstep (jointSigma S) unitRel Unit
    (jointAdv S P) () h s hlt
  rw [hget] at hc
  exact ⟨ω, hc, hl⟩

/-- **First fork, soundness** (`forkBSoundStatement`). -/
theorem forkBSound (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    forkBSoundStatement S := by
  intro P qH x₁ x₂ hsup
  letI : Fintype Chal := Fintype.ofFinite Chal
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  obtain ⟨log₁, log₂, s, hx₁, hx₂, hcf₁, hcf₂, hneq, -⟩ :=
    forkReplay_success_log_props (runJ S P) (qb qH) (Sum.inr ()) (jForkPoint qH) hsup
  have htgt : x₁.target = x₂.target :=
    FiatShamir.Fork.runTrace_target_eq_of_mem_forkReplay (jointSigma S) unitRel Unit
      (jointAdv S P) qH () x₁ x₂ s hsup hcf₁ hcf₂
  obtain ⟨ω₁, hc₁, hl₁⟩ := cached_target_eq_logged S P qH hx₁ hcf₁
  obtain ⟨ω₂, hc₂, hl₂⟩ := cached_target_eq_logged S P qH hx₂ hcf₂
  have hω : ω₁ ≠ ω₂ := by
    intro h; apply hneq; rw [hl₁, hl₂, h]
  obtain ⟨hf₁, ⟨ωB₁, hB₁, hv₁⟩, -, -⟩ := runJ_facts S P (mem_support_runJ_of_replayFirstRun S P hx₁)
  obtain ⟨hf₂, ⟨ωB₂, hB₂, hv₂⟩, -, -⟩ := runJ_facts S P (mem_support_runJ_of_replayFirstRun S P hx₂)
  have ht₁ : x₁.target = ((), S.hashB x₁.forgery.2.2.1) := by
    simp only [FiatShamir.Fork.Trace.target]; rw [hf₁]
  have ht₂ : x₂.target = ((), S.hashB x₂.forgery.2.2.1) := by
    simp only [FiatShamir.Fork.Trace.target]; rw [hf₂]
  rw [ht₁] at hc₁; rw [ht₂] at hc₂
  rw [hB₁] at hc₁; rw [hB₂] at hc₂
  cases hc₁; cases hc₂
  have hver₁ := FiatShamir.Fork.verified_of_forkPoint_eq_some Unit hcf₁
  have hver₂ := FiatShamir.Fork.verified_of_forkPoint_eq_some Unit hcf₂
  rw [hv₁] at hver₁; rw [hv₂] at hver₂
  simp only [Setting.accepts, CompactFS.accepts, Bool.and_eq_true, decide_eq_true_eq]
    at hver₁ hver₂
  obtain ⟨⟨hok₁, hck₁, hch₁⟩, -⟩ := hver₁
  obtain ⟨⟨-, hck₂, hch₂⟩, -⟩ := hver₂
  have hhash : S.hashB x₁.forgery.2.2.1 = S.hashB x₂.forgery.2.2.1 := by
    have := htgt; rw [ht₁, ht₂] at this; exact (Prod.mk.inj this).2
  simp only [Setting.hashB, Sum.inl.injEq, Prod.mk.injEq] at hhash
  obtain ⟨hst, hfm⟩ := hhash
  refine ⟨hok₁, hst.symm, hck₁, ?_, ?_, ?_⟩
  · rw [hst]; exact hck₂
  · rw [hfm, hst]
  · rw [hch₁, hst, hch₂]; exact hω

end Jx

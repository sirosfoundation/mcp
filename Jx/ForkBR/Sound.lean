-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.ForkBR.TargetEq

/-!
# 3.8 Soundness of the second fork and of the extractor

The first traces `x₁`, `y₁` of the two successful first forks are accepted (`forkB_fst_facts`),
so their `R` proofs pass the checks and carry the `R` challenges; their `R` hash inputs are equal
and the `R` challenges differ (`forkBR_target`): an `R` transcript pair for the `R` statement of
`x₁`'s output (**`forkBRSound`**). With the first fork's soundness (`forkBSound`: `ok`, the `B`
pair), every output of the extractor has `ok o` and A3b's pairs (**`jointExtractor_sound`**, the
top theorem for `jointExtractorSoundStatement`).
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal]

/-- **Second fork, soundness** (`forkBRSoundStatement`). -/
theorem forkBRSound (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    forkBRSoundStatement S := by
  intro P qH r₁ r₂ h
  letI : Fintype Chal := Fintype.ofFinite Chal
  obtain ⟨x₁, x₂, y₁, y₂, rfl, rfl, hr₁, hr₂, hR, hω⟩ := forkBR_target S P qH h
  refine ⟨x₁, x₂, y₁, y₂, rfl, rfl, ?_⟩
  obtain ⟨-, ωB₁, -, hacc₁⟩ := forkB_fst_facts S P qH hr₁
  obtain ⟨-, ωB₂, -, hacc₂⟩ := forkB_fst_facts S P qH hr₂
  simp only [Setting.accepts, CompactFS.accepts, Bool.and_eq_true, decide_eq_true_eq]
    at hacc₁ hacc₂
  obtain ⟨-, hck₁, hch₁⟩ := hacc₁
  obtain ⟨-, hck₂, hch₂⟩ := hacc₂
  simp only [Setting.hashR, Sum.inr.injEq, Prod.mk.injEq] at hR
  obtain ⟨hst, hfm⟩ := hR
  refine ⟨hst, hck₁, ?_, ?_, ?_⟩
  · rw [← hst]; exact hck₂
  · rw [← hfm, hst]
  · rw [hch₁, ← hst, hch₂]; exact hω

/-- **Soundness of the extractor** (`jointExtractorSoundStatement`; top theorem). -/
theorem jointExtractor_sound (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    jointExtractorSoundStatement S := by
  intro P q o b₂ r₂ h
  letI : Fintype Chal := Fintype.ofFinite Chal
  simp only [jointExtractor, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨r, hr, hm⟩ := h
  rcases r with _ | ⟨_ | ⟨x₁, x₂⟩, _ | ⟨y₁, y₂⟩⟩ <;> simp only [reduceCtorEq] at hm
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm
  obtain ⟨x₁', x₂', y₁', y₂', h₁, h₂, hr₁, -, -, -⟩ := forkBR_target S P (q + 1) hr
  cases h₁; cases h₂
  obtain ⟨hok, -, hB⟩ := forkBSound S P (q + 1) x₁ x₂ hr₁
  obtain ⟨x₁'', x₂'', y₁'', y₂'', h₁', h₂', -, hRp⟩ := forkBRSound S P (q + 1) _ _ hr
  cases h₁'; cases h₂'
  exact ⟨hok, hB, hRp⟩

end Jx

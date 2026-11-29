-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.Arith.Mono
import Jx.ForkBR.Bound
import Jx.ForkBR.Sound

/-!
# 4.2 Joint extraction, composed variant (the main theorem)

For a prover with at most `q` random-oracle queries, `Q = q + 2`, `h = |Chal|`:

* `fb Q (1/h) ε ≤ Pr[forkB succeeds]` (`forkB_bound`);
* `fb Q (1/h) Pr[forkB succeeds] ≤ Pr[forkBR succeeds]` (`forkBR_bound`);
* so `fb (fb ε) ≤ Pr[forkBR succeeds]` (`fb_fb_le`, by monotonicity);
* every success of `forkBR` is mapped by the extractor to `(o, b₂, r₂)` with `ok o` and A3b's
  pairs (`forkBRSound`, `jointExtractor_sound`), so `Pr[forkBR succeeds]` is at most the
  probability of that event (`probEvent_forkBR_le_extractor`).

With `δ = ε (ε/Q − 1/h) = fb Q (1/h) ε`, this is `jointExtractionStatement`
(**`jointExtraction_composed`**).
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal] [Fintype Chal]

/-- Every success of the second fork yields an extractor output with `ok o` and A3b's pairs. -/
theorem probEvent_forkBR_le_extractor
    (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ) :
    letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
    Pr[fun r => r.isSome | forkBR S P (q + 1)] ≤
      Pr[fun r => ∃ o b₂ r₂, r = some (o, b₂, r₂) ∧
          S.ok o = true ∧ A3bPairs S o (S.proofB o) b₂ (S.proofR o) r₂
        | jointExtractor S P q] := by
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  have hsound := jointExtractor_sound S P q
  simp only [jointExtractor, bind_pure_comp] at hsound ⊢
  rw [probEvent_map]
  refine probEvent_mono fun r hr hsome => ?_
  rcases r with _ | ⟨r₁, r₂⟩
  · simp at hsome
  obtain ⟨x₁, x₂, y₁, y₂, rfl, rfl, -⟩ := forkBRSound S P (q + 1) r₁ r₂ hr
  refine ⟨_, _, _, rfl, hsound _ _ _ ?_⟩
  rw [support_map]
  exact ⟨_, hr, rfl⟩

/-- **Joint extraction, composed variant** (`jointExtractionStatement`; the main theorem). -/
theorem jointExtraction_composed (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    jointExtractionStatement S := by
  intro P q hP
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  exact (fb_fb_le (forkB_bound S P q hP) (forkBR_bound S P q hP)).trans
    (probEvent_forkBR_le_extractor S P q)

end Jx

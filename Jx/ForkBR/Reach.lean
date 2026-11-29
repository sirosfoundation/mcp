-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.ForkB.Sound
import Jx.Log.ForkReplay

/-!
# 3.3 The second fork: its index and reachability

`rIndex S qH r = some s` means `r = some (x₁, x₂)` with the `R` verifier input of `x₁`'s output at
position `s` of `x₁`'s live log (`rIndex_eq_some`). A logged run of `forkB` starts with a logged
run of `runJ` with output `x₁` (`Log.replayFirstRun_forkReplay_prefix`), whose challenge queries
are as many as the entries of `x₁`'s live log (VCV-io's `runTrace_queryLog_length_eq`); so the
`s`-th challenge query of the logged `forkB` run exists (**`forkBRReachable`**). A success of
`forkB` has a first trace of `runJ` that is accepted (`forkB_fst_facts`).
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal]

omit [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal] in
/-- What `rIndex S qH r = some s` means. -/
theorem rIndex_eq_some (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) {qH : ℕ}
    {r : Option (JTrace StmtB CommitB StmtR CommitR Chal Out ×
      JTrace StmtB CommitB StmtR CommitR Chal Out)} {s : Fin (qH + 1)}
    (h : rIndex S qH r = some s) :
    ∃ x₁ x₂, r = some (x₁, x₂) ∧ (s : ℕ) < x₁.queryLog.length ∧
      x₁.queryLog[(s : ℕ)]? = some ((), S.hashR x₁.forgery.2.2.1) := by
  rcases r with _ | ⟨x₁, x₂⟩
  · simp [rIndex] at h
  · refine ⟨x₁, x₂, rfl, ?_⟩
    simp only [rIndex, Option.bind_some] at h
    split_ifs at h with h1 h2
    obtain rfl := (Option.some.inj h)
    refine ⟨h1, ?_⟩
    have hp := List.findIdx_getElem (w := h1)
    rw [List.getElem?_eq_getElem h1]
    simpa using hp

/-- **Second fork, reachability** (`forkBRReachableStatement`). -/
theorem forkBRReachable (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    forkBRReachableStatement S := by
  intro P qH r log hr s hs
  obtain ⟨x₁, x₂, rfl, hlt, -⟩ := rIndex_eq_some S hs
  obtain ⟨L, R, hL, rfl⟩ := Log.replayFirstRun_forkReplay_prefix (runJ S P) (qb qH) (Sum.inr ())
    (jForkPoint qH) hr
  have hlen := FiatShamir.Fork.runTrace_queryLog_length_eq (jointSigma S) unitRel Unit
    (jointAdv S P) () hL
  apply QueryLog.getQueryValue?_isSome_of_lt
  rw [QueryLog.getQ_append, List.length_append]
  unfold QueryLog.countQ at hlen
  refine Nat.lt_of_lt_of_le (hlen ▸ hlt) ?_
  convert Nat.le_add_right _ _ using 4

/-- A success `(x₁, x₂)` of `forkB` has a first trace of `runJ` that is accepted with its cached
`B` challenge and its `R` challenge. -/
theorem forkB_fst_facts (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ)
    {x₁ x₂ : JTrace StmtB CommitB StmtR CommitR Chal Out}
    (h : some (x₁, x₂) ∈ support (forkB S P qH)) :
    x₁ ∈ support (runJ S P) ∧ ∃ ωB, x₁.roCache ((), S.hashB x₁.forgery.2.2.1) = some ωB ∧
      S.accepts x₁.forgery.2.2.1 ωB x₁.forgery.2.2.2 = true := by
  letI : Fintype Chal := Fintype.ofFinite Chal
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  obtain ⟨log₁, -, s, hx₁, -, hcf₁, -⟩ :=
    forkReplay_success_log_props (runJ S P) (qb qH) (Sum.inr ()) (jForkPoint qH) h
  have ht := mem_support_runJ_of_replayFirstRun S P hx₁
  obtain ⟨-, ⟨ωB, hB, hv⟩, -, -⟩ := runJ_facts S P ht
  have hver := FiatShamir.Fork.verified_of_forkPoint_eq_some Unit hcf₁
  exact ⟨ht, ωB, hB, hv ▸ hver⟩

end Jx

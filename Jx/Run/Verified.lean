-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.Run.Split

/-!
# 1.4 One wrapped run: verified, fork points, acceptance

For every trace `t` of the wrapped run `runJ` of a prover with at most `q` random-oracle queries,
with `o` its output and `ωR` its `R` challenge (`runJ_facts`, `runJ_length`):

* the forgery's hash input is `((), S.hashB o)` (VCV-io's `Trace.target`);
* the cache answers `((), S.hashB o)` with some `ωB` and `((), S.hashR o)` with `ωR`, and
  `t.verified = S.accepts o ωB ωR` (`verified_iff`: verified exactly when `o` is accepted with the
  cached challenges);
* every cached input is in the live query log, which has at most `q + 2` entries; so both
  verifier inputs are in the log at a position `< q + 2` (`hashB_mem_log`, `hashR_mem_log`);
* the fork point (within `q + 2` slots) is defined exactly when `t` is verified
  (`forkPoint_isSome_eq`), and the index `rIndex` of a first fork with first trace `t` is defined
  (`rIndex_isSome`).

Hence **acceptance** (`acceptanceStatement`): the probability that `runJ` has a fork point is `ε`.
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

section joint

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal]

omit [DecidableEq Chal] in
/-- After `jPre`, the cache answers the `R` input with the returned `R` challenge, and every cached
input is in the log. -/
theorem preRun_facts (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out)
    {z : (Out × Chal) × FiatShamir.Fork.simSt Unit (HashIn StmtB CommitB StmtR CommitR) Chal}
    (hz : z ∈ support (preRun S P)) :
    z.2.1 ((), S.hashR z.1.1) = some z.1.2 ∧ (∀ x v, z.2.1 x = some v → x ∈ z.2.2) := by
  refine ⟨?_, RO.cache_mem_log (jPre S P) hz⟩
  simp only [preRun, jPre, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
  obtain ⟨⟨o, st₁⟩, -, ⟨ωR, st₂⟩, h₂, rfl⟩ := hz
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inr] at h₂
  exact (RO.roImpl_run_support ((), S.hashR o) st₁ h₂).1

/-- The support of `finishJ`. -/
theorem mem_support_finishJ (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (o : Out) (ωR : Chal)
    (st : FiatShamir.Fork.simSt Unit (HashIn StmtB CommitB StmtR CommitR) Chal)
    {t : JTrace StmtB CommitB StmtR CommitR Chal Out} (ht : t ∈ support (finishJ S o ωR st)) :
    ∃ w ∈ support ((FiatShamir.Fork.roImpl Unit (HashIn StmtB CommitB StmtR CommitR) Chal
        ((), S.hashB o)).run st),
      { forgery := ((), (S.hashB o, (o, ωR))), advCache := ∅, roCache := w.2.1,
        queryLog := w.2.2, verified := S.accepts o w.1 ωR } = t := by
  simpa [finishJ] using ht

variable [Inhabited Out] [Inhabited Chal] [SampleableType Chal]

/-- **One wrapped run.** For a prover with at most `q` random-oracle queries, every trace of
`runJ` has the forgery `((), (S.hashB o, (o, ωR)))`, caches `ωB` at the `B` input and `ωR` at
the `R` input with `verified = S.accepts o ωB ωR`, and has every cached input in its log (no
query bound needed). -/
theorem runJ_facts (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out)
    {t : JTrace StmtB CommitB StmtR CommitR Chal Out} (ht : t ∈ support (runJ S P)) :
    t.forgery = ((), (S.hashB t.forgery.2.2.1, (t.forgery.2.2.1, t.forgery.2.2.2))) ∧
    (∃ ωB, t.roCache ((), S.hashB t.forgery.2.2.1) = some ωB ∧
      t.verified = S.accepts t.forgery.2.2.1 ωB t.forgery.2.2.2) ∧
    t.roCache ((), S.hashR t.forgery.2.2.1) = some t.forgery.2.2.2 ∧
    (∀ x v, t.roCache x = some v → x ∈ t.queryLog) := by
  rw [runJ_eq, mem_support_bind_iff] at ht
  obtain ⟨z, hz, ht⟩ := ht
  obtain ⟨w, hw, rfl⟩ := mem_support_finishJ S z.1.1 z.1.2 z.2 ht
  obtain ⟨hR, hcl⟩ := preRun_facts S P hz
  have hstep := RO.roImpl_run_support ((), S.hashB z.1.1) z.2 hw
  refine ⟨rfl, ⟨w.1, hstep.1, rfl⟩, ?_, ?_⟩
  · exact RO.roImpl_run_inv (RO.missInv_cached _ _) _ z.2 hR hw
  · exact RO.roImpl_run_inv RO.missInv_cache_mem_log _ z.2 hcl hw

/-- For a prover with at most `q` random-oracle queries, the live query log of every trace of
`runJ` has at most `q + 2` entries. -/
theorem runJ_length (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ)
    (hP : IsQueryBoundP P (· matches .inr _) q)
    {t : JTrace StmtB CommitB StmtR CommitR Chal Out} (ht : t ∈ support (runJ S P)) :
    t.queryLog.length ≤ q + 2 := by
  rw [runJ_eq, mem_support_bind_iff] at ht
  obtain ⟨z, hz, ht⟩ := ht
  obtain ⟨w, hw, rfl⟩ := mem_support_finishJ S z.1.1 z.1.2 z.2 ht
  have hlen : z.2.2.length ≤ q + 1 := by
    simpa using FiatShamir.Fork.queryLog_length_le_of_nmaHashQueryBound
      (M := Unit) (jPre_bound S P q hP) (∅, []) hz
  rcases (RO.roImpl_run_support ((), S.hashB z.1.1) z.2 hw).2 with ⟨_, h⟩ | ⟨_, h⟩
  · simp only [h]; omega
  · simp only [h, List.length_append, List.length_singleton]; omega

/-- **Verified** exactly when the output is accepted with the cached challenges. -/
theorem verified_iff (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out)
    {t : JTrace StmtB CommitB StmtR CommitR Chal Out} (ht : t ∈ support (runJ S P)) :
    t.verified = true ↔ ∃ ωB ωR, t.roCache ((), S.hashB t.forgery.2.2.1) = some ωB ∧
      t.roCache ((), S.hashR t.forgery.2.2.1) = some ωR ∧
      S.accepts t.forgery.2.2.1 ωB ωR = true := by
  obtain ⟨-, ⟨ωB, hB, hv⟩, hR, -⟩ := runJ_facts S P ht
  constructor
  · intro h; exact ⟨ωB, _, hB, hR, hv ▸ h⟩
  · rintro ⟨ωB', ωR', hB', hR', h⟩
    rw [hB] at hB'; rw [hR] at hR'
    cases hB'; cases hR'
    rw [hv]; exact h

/-- A cached input is in the log, and the first position where any predicate true at it holds is
below the length and `< q + 2`. -/
theorem findIdx_lt_of_cached (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ)
    (hP : IsQueryBoundP P (· matches .inr _) q)
    {t : JTrace StmtB CommitB StmtR CommitR Chal Out} (ht : t ∈ support (runJ S P))
    {x : Unit × HashIn StmtB CommitB StmtR CommitR} {v : Chal} (hx : t.roCache x = some v) :
    x ∈ t.queryLog ∧ ∀ p : Unit × HashIn StmtB CommitB StmtR CommitR → Bool, p x = true →
      t.queryLog.findIdx p < t.queryLog.length ∧ t.queryLog.findIdx p < q + 2 := by
  obtain ⟨-, -, -, hcl⟩ := runJ_facts S P ht
  have hlen := runJ_length S P q hP ht
  have hmem := hcl x v hx
  refine ⟨hmem, fun p hp => ?_⟩
  have h1 : t.queryLog.findIdx p < t.queryLog.length :=
    List.findIdx_lt_length_of_exists ⟨x, hmem, hp⟩
  exact ⟨h1, by omega⟩

/-- The `B` verifier input is in the log at a position `< q + 2`. -/
theorem hashB_mem_log (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ)
    (hP : IsQueryBoundP P (· matches .inr _) q)
    {t : JTrace StmtB CommitB StmtR CommitR Chal Out} (ht : t ∈ support (runJ S P)) :
    ((), S.hashB t.forgery.2.2.1) ∈ t.queryLog ∧
      ∀ p : Unit × HashIn StmtB CommitB StmtR CommitR → Bool,
        p ((), S.hashB t.forgery.2.2.1) = true →
        t.queryLog.findIdx p < t.queryLog.length ∧ t.queryLog.findIdx p < q + 2 := by
  obtain ⟨-, ⟨ωB, hB, -⟩, -, -⟩ := runJ_facts S P ht
  exact findIdx_lt_of_cached S P q hP ht hB

/-- The `R` verifier input is in the log at a position `< q + 2`. -/
theorem hashR_mem_log (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ)
    (hP : IsQueryBoundP P (· matches .inr _) q)
    {t : JTrace StmtB CommitB StmtR CommitR Chal Out} (ht : t ∈ support (runJ S P)) :
    ((), S.hashR t.forgery.2.2.1) ∈ t.queryLog ∧
      ∀ p : Unit × HashIn StmtB CommitB StmtR CommitR → Bool,
        p ((), S.hashR t.forgery.2.2.1) = true →
        t.queryLog.findIdx p < t.queryLog.length ∧ t.queryLog.findIdx p < q + 2 := by
  obtain ⟨-, -, hR, -⟩ := runJ_facts S P ht
  exact findIdx_lt_of_cached S P q hP ht hR

/-- **Fork point** defined exactly when verified. -/
theorem forkPoint_isSome_eq (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ)
    (hP : IsQueryBoundP P (· matches .inr _) q)
    {t : JTrace StmtB CommitB StmtR CommitR Chal Out} (ht : t ∈ support (runJ S P)) :
    (jForkPoint (q + 1) t).isSome = t.verified := by
  obtain ⟨hf, -⟩ := runJ_facts S P ht
  obtain ⟨hmem, hidx⟩ := hashB_mem_log S P q hP ht
  have htgt : t.target = ((), S.hashB t.forgery.2.2.1) := by
    simp only [FiatShamir.Fork.Trace.target]; rw [hf]
  rw [← htgt] at hmem hidx
  cases hv : t.verified <;> simp [jForkPoint, FiatShamir.Fork.forkPoint, hmem, hv]
  exact Nat.le_of_lt_succ (hidx _ (by simp)).2

/-- **rIndex** of a first fork whose first trace is a trace of `runJ` is defined. -/
theorem rIndex_isSome (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ)
    (hP : IsQueryBoundP P (· matches .inr _) q)
    {t : JTrace StmtB CommitB StmtR CommitR Chal Out} (ht : t ∈ support (runJ S P))
    (t' : JTrace StmtB CommitB StmtR CommitR Chal Out) :
    (rIndex S (q + 1) (some (t, t'))).isSome := by
  obtain ⟨-, hidx⟩ := hashR_mem_log S P q hP ht
  obtain ⟨h1, h2⟩ := hidx (fun y => decide (y = ((), S.hashR t.forgery.2.2.1))) (by simp)
  simp [rIndex, h1, Nat.lt_succ_iff.mp h2]

/-- **Acceptance** (`acceptanceStatement`). -/
theorem acceptance [Fintype Chal] (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    acceptanceStatement S := by
  intro P q hP
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  rw [jointVerifyRun_eq, ← probEvent_eq_eq_probOutput, probEvent_map]
  refine probEvent_ext fun t ht => ?_
  simp [forkPoint_isSome_eq S P q hP ht]

end joint

end Jx

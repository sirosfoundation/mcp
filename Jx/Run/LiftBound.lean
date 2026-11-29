-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.Statements

/-!
# 1.1 Query bounds of the lifted prover and of the adversary

Renaming the oracle (`liftProver`) maps each query to exactly one query, a random-oracle query to
a random-oracle query, so it preserves the bound on random-oracle queries (`liftBound`). The
adversary `jointAdv` adds the two verifier queries (`advBound`); `jPre`, the adversary up to and
including its `R` query, adds one (`jPre_bound`).
-/

open OracleComp OracleSpec

namespace Jx

/-- A simulation that answers each query with a computation making at most one `p'`-query, and
none unless the query is a `p`-query, preserves a bound on `p`-queries. -/
theorem isQueryBoundP_simulateQ_of_step {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} {p : ι → Prop} [DecidablePred p] {p' : ι' → Prop}
    [DecidablePred p'] (impl : QueryImpl spec (OracleComp spec'))
    (hstep : ∀ t, IsQueryBoundP (impl t) p' (if p t then 1 else 0))
    {α : Type} (oa : OracleComp spec α) (n : ℕ) (h : IsQueryBoundP oa p n) :
    IsQueryBoundP (simulateQ impl oa) p' n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rw [simulateQ_query_bind]
      have hb := isQueryBoundP_bind (hstep t) (fun u _ => ih u _ (h.2 u))
      refine hb.mono ?_
      by_cases hp : p t
      · have := h.1.resolve_left (not_not.mpr hp)
        simp only [hp, if_true]; omega
      · simp [hp]

/-- **Lift bound** (`liftBoundStatement`). -/
theorem liftBound : liftBoundStatement := by
  intro StmtB CommitB StmtR CommitR Chal Out P q hP
  refine isQueryBoundP_simulateQ_of_step liftImpl (fun t => ?_) P q hP
  cases t with
  | inl n => exact (isQueryBoundP_query_iff _ (Sum.inl n) _).mpr (by simp)
  | inr x => exact (isQueryBoundP_query_iff _ (Sum.inr ((), x)) _).mpr (by simp)

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

/-- The adversary `jointAdv` up to and including its `R` query: run the prover, then query the
`R` verifier input of its output; return the output and the `R` challenge. -/
def jPre (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) :
    OracleComp (VSpec StmtB CommitB StmtR CommitR Chal) (Out × Chal) := do
  let o ← liftProver P
  let ωR ← (VSpec StmtB CommitB StmtR CommitR Chal).query (.inr ((), S.hashR o))
  pure (o, ωR)

/-- A single random-oracle query is one random-oracle query. -/
theorem query_bound (x : Unit × HashIn StmtB CommitB StmtR CommitR) :
    FiatShamir.nmaHashQueryBound (M := Unit) (Commit := HashIn StmtB CommitB StmtR CommitR)
      (Chal := Chal)
      ((VSpec StmtB CommitB StmtR CommitR Chal).query (.inr x) :
        OracleComp (VSpec StmtB CommitB StmtR CommitR Chal) Chal) 1 :=
  (isQueryBoundP_query_iff _ (Sum.inr x) _).mpr (by simp)

/-- `jPre` makes at most `q + 1` random-oracle queries. -/
theorem jPre_bound (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ)
    (hP : IsQueryBoundP P (· matches .inr _) q) :
    FiatShamir.nmaHashQueryBound (M := Unit) (Commit := HashIn StmtB CommitB StmtR CommitR)
      (Chal := Chal) (jPre S P) (q + 1) :=
  isQueryBoundP_bind (liftBound P q hP) (fun o _ => by
    simpa only [FiatShamir.nmaHashQueryBound, bind_pure_comp, isQueryBoundP_map_iff] using query_bound ((), S.hashR o))

section joint

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal]

/-- **Adversary bound** (`advBoundStatement`). -/
theorem advBound (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    advBoundStatement S := by
  intro P q hP
  refine isQueryBoundP_bind (n := q) (m := 1 + 1) (liftBound P q hP) (fun o _ => ?_)
  refine isQueryBoundP_bind (query_bound ((), S.hashR o)) (fun ωR _ => ?_)
  simpa only [FiatShamir.nmaHashQueryBound, bind_pure_comp, isQueryBoundP_map_iff] using query_bound ((), S.hashB o)

end joint

end Jx

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.Encoding

/-!
# 0.4 Extractor: two nested replay forks (composed variant)

* `forkB`: VCV-io's replay fork of the wrapped run `runJ` at `forkPoint`, the position of the `B`
  verifier input `S.hashB o` in the live query log. A success returns two traces whose outputs
  have the same `B` hash input (statement and first message) and different `B` challenges.
* `rIndex`: the position of the `R` verifier input `S.hashR o` of the first trace's output in that
  trace's live query log (as `forkPoint` does for `B`).
* `forkBR`: the replay fork of the whole first fork `forkB` at `rIndex`. A success returns two
  successful first forks whose first traces have the same `R` hash input and different `R`
  challenges.
* `jointExtractor`: `(o, b₂, r₂)`, with `o` the output of the first trace of the first `forkB`
  run, `b₂` the `B` proof of its second trace, and `r₂` the `R` proof of the first trace of the
  second `forkB` run.

The live query log of a trace lists the cache misses of its run, in order; the `s`-th entry is the
input of the `s`-th challenge query `Sum.inr ()` of the wrapped run. A `forkB` run starts with a
whole `runJ` run, so the first trace's log positions are also positions of `forkB`'s challenge
queries, which is what `forkBR` forks at.

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

section joint

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal]

/-- **First fork**, at the `B` verifier input (VCV-io's `forkReplay` with `forkPoint`): replay
`runJ` up to the challenge query of `S.hashB o`, answer it afresh, run on. -/
noncomputable def forkB (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal)
      (Option (JTrace StmtB CommitB StmtR CommitR Chal Out ×
        JTrace StmtB CommitB StmtR CommitR Chal Out)) :=
  forkReplay (runJ S P) (qb qH) (Sum.inr ()) (jForkPoint qH)

/-- The fork index of the second fork: the position of the `R` verifier input
`((), S.hashR o)` of the first trace's output `o` in the first trace's live query log (its first
occurrence, found when `findIdx` is below the length), when it occurs there at a position `≤ qH`;
`none` otherwise (and when the first fork failed). Equality is tested with `decide`, from the
`DecidableEq` instances. -/
def rIndex (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) (qH : ℕ)
    (r : Option (JTrace StmtB CommitB StmtR CommitR Chal Out ×
      JTrace StmtB CommitB StmtR CommitR Chal Out)) : Option (Fin (qH + 1)) :=
  r.bind fun p =>
    let tgt : Unit × HashIn StmtB CommitB StmtR CommitR := ((), S.hashR p.1.forgery.2.2.1)
    let idx := p.1.queryLog.findIdx (fun y => decide (y = tgt))
    if idx < p.1.queryLog.length then
      if h : idx < qH + 1 then some ⟨idx, h⟩ else none
    else none

/-- **Second fork** (composed): replay the whole first fork `forkB` up to the challenge query of
the `R` verifier input of its first trace, answer it afresh, run on (including the second
`forkB` run's own fork). -/
noncomputable def forkBR (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal)
      (Option (Option (JTrace StmtB CommitB StmtR CommitR Chal Out ×
          JTrace StmtB CommitB StmtR CommitR Chal Out) ×
        Option (JTrace StmtB CommitB StmtR CommitR Chal Out ×
          JTrace StmtB CommitB StmtR CommitR Chal Out))) :=
  forkReplay (forkB S P qH) (qb qH) (Sum.inr ()) (rIndex S qH)

/-- **The joint extractor** for a prover with at most `q` hash queries (fork budget
`qH = q + 1`: the prover's `q` queries and the two verifier queries). On success it returns
`(o, b₂, r₂)`: `o` the output of the first trace `x₁` of the first `forkB` run, `b₂` the `B`
proof of that run's second trace `x₂`, `r₂` the `R` proof of the first trace `y₁` of the second
`forkB` run. -/
noncomputable def jointExtractor (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal) (Option (Out × ProofB × ProofR)) := do
  let r ← forkBR S P (q + 1)
  pure (match r with
    | some (some (x₁, x₂), some (y₁, _)) =>
        some (x₁.forgery.2.2.1, S.proofB x₂.forgery.2.2.1, S.proofR y₁.forgery.2.2.1)
    | _ => none)

end joint

end Jx

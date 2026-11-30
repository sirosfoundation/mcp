-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.Setting
import VCVio.CryptoFoundations.FiatShamir.Sigma.Fork

/-!
# 0.2 Oracle: the prover's oracles and the joint acceptance experiment (`ε`)

A prover is an `OracleComp` with uniform sampling (`unifSpec`) and one random oracle on tagged
inputs (`HashIn`), returning an output `o`. The joint acceptance experiment `jointVerifyRun` runs
the prover against a lazily sampled random oracle (a cache; a fresh uniform challenge on a miss),
then both verifiers of `o` against the same oracle (`R` first, then `B`, as the adversary
`jointAdv` of 0.3 queries them), and returns whether `o` is accepted (`Setting.accepts`). Its
probability of `true` is `ε`, the joint acceptance probability of the statements (0.5).

The oracle implementation is VCV-io's (`FiatShamir.Fork.unifFwd`, `FiatShamir.Fork.roImpl`), which
keys the oracle by `M × Commit`; here `M := Unit` and `Commit := HashIn …`, so the prover's oracle
is renamed along the bijection `x ↦ ((), x)` (`liftProver`).

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

/-- The prover's oracles: uniform sampling and the one tagged random oracle. -/
abbrev ProverSpec (StmtB CommitB StmtR CommitR Chal : Type) :=
  unifSpec + (HashIn StmtB CommitB StmtR CommitR →ₒ Chal)

/-- VCV-io's form of the same oracles: the random oracle keyed by `M × Commit` with `M := Unit`
and `Commit := HashIn …`. -/
abbrev VSpec (StmtB CommitB StmtR CommitR Chal : Type) :=
  unifSpec + (Unit × HashIn StmtB CommitB StmtR CommitR →ₒ Chal)

/-- Rename the random oracle's inputs from `x` to `((), x)`; uniform queries are unchanged. -/
def liftImpl : QueryImpl (ProverSpec StmtB CommitB StmtR CommitR Chal)
    (OracleComp (VSpec StmtB CommitB StmtR CommitR Chal)) :=
  fun t => match t with
    | .inl n => (VSpec StmtB CommitB StmtR CommitR Chal).query (.inl n)
    | .inr x => (VSpec StmtB CommitB StmtR CommitR Chal).query (.inr ((), x))

/-- The prover against VCV-io's form of the oracles. -/
def liftProver {α : Type} (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) α) :
    OracleComp (VSpec StmtB CommitB StmtR CommitR Chal) α :=
  simulateQ liftImpl P

section joint

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal]

/-- **The joint acceptance experiment** (`ε := Pr[= true | jointVerifyRun S P]`). Run the prover
`P` against a lazily sampled random oracle (starting from the empty cache; on a miss, one fresh
challenge from the wrapped oracle `Sum.inr ()`, which is uniform), obtaining `o`; then the `R`
verifier hashes `S.hashR o` and the `B` verifier hashes `S.hashB o` with the same oracle (in the
order of `jointAdv`); return whether `o` is accepted (`S.accepts`: `ok` and both verifiers). -/
noncomputable def jointVerifyRun (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal) Bool :=
  (simulateQ (FiatShamir.Fork.unifFwd Unit (HashIn StmtB CommitB StmtR CommitR) Chal +
      FiatShamir.Fork.roImpl Unit (HashIn StmtB CommitB StmtR CommitR) Chal) (do
    let o ← liftProver P
    let ωR ← (VSpec StmtB CommitB StmtR CommitR Chal).query (.inr ((), S.hashR o))
    let ωB ← (VSpec StmtB CommitB StmtR CommitR Chal).query (.inr ((), S.hashB o))
    pure (S.accepts o ωB ωR))).run' (∅, [])

end joint

end Jx

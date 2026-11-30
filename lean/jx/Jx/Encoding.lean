-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.Oracle

/-!
# 0.3 Encoding: the joint check as a Σ-protocol, the prover as an NMA adversary

VCV-io's Fiat–Shamir forking infrastructure (`FiatShamir.Fork.runTrace`, `Fork.forkPoint`,
`Fork.replayForkingBound`) is stated for a managed-RO NMA adversary against `FiatShamir σ hr M`.
To use it unchanged, the joint check is encoded as the verifier of a Σ-protocol `jointSigma`
(statement and witness `Unit`; commitment: a hash input; response: the output `o` and the `R`
challenge), and the prover as the adversary `jointAdv`: it runs `P`, then queries the `R`
verifier input and the `B` verifier input of `o`, and returns `(S.hashB o, (o, ωR))`.

The wrapped run `runJ` (VCV-io's `runTrace`) records the forgery, the random-oracle cache, the
live query log and the `verified` flag; `verified` holds exactly when the cached challenge of
`S.hashB o` and the returned `ωR` make `o` accepted (`Setting.accepts`: `ok` and both
verifiers; `jointSigma.verify`).

Only `jointSigma.verify` is used: the prover, simulator and extractor fields are placeholders.
Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

section joint

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal]

/-- The joint check as a Σ-protocol verifier: commitment `c` (a hash input), challenge `ω`,
response `(o, ωR)`; it accepts when `c` is the `B` hash input of `o` and `o` is accepted
(`Setting.accepts`) with the challenges `ω` (for `B`) and `ωR` (for `R`). Only `verify` is
used. -/
def jointSigma (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    SigmaProtocol Unit Unit (HashIn StmtB CommitB StmtR CommitR) Unit Chal (Out × Chal)
      (fun _ _ => true) where
  commit _ _ := pure (S.hashB default, ())
  respond _ _ _ _ := pure (default, default)
  verify _ c ω r := decide (c = S.hashB r.1) && S.accepts r.1 ω r.2
  sim _ := pure (S.hashB default)
  extract _ _ _ _ := pure ()

/-- The trivial relation generator (`Stmt = Wit = Unit`). -/
def unitRel : GenerableRelation Unit Unit (fun _ _ => true) where
  gen := pure ((), ())
  gen_sound _ _ _ := rfl

/-- The prover as a managed-RO NMA adversary: run `P` (renamed oracle), query the `R` verifier
input of its output `o` (answer `ωR`), then the `B` verifier input; return message `()`,
commitment `S.hashB o`, response `(o, ωR)`, and an empty programmed cache. -/
def jointAdv (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) :
    SignatureAlg.managedRoNmaAdv
      (FiatShamir (m := OracleComp (VSpec StmtB CommitB StmtR CommitR Chal))
        (jointSigma S) unitRel Unit) where
  main _ := do
    let o ← liftProver P
    let ωR ← (VSpec StmtB CommitB StmtR CommitR Chal).query (.inr ((), S.hashR o))
    let _ ← (VSpec StmtB CommitB StmtR CommitR Chal).query (.inr ((), S.hashB o))
    pure (((), (S.hashB o, (o, ωR))), ∅)

/-- The fork budget of the wrapped oracle: no uniform query is forked; the challenge oracle
`Sum.inr ()` has `qH + 1` fork slots (indices `0, …, qH` of the live query log). -/
abbrev qb (qH : ℕ) : ℕ ⊕ Unit → ℕ := fun j => match j with | .inl _ => 0 | .inr () => qH

/-- The trace type of the wrapped joint run. Its forgery is `((), (c, (o, ωR)))`, so
`x.forgery.2.2.1` is the output `o` and `x.forgery.2.2.2` the `R` challenge. -/
abbrev JTrace (StmtB CommitB StmtR CommitR Chal Out : Type) :=
  FiatShamir.Fork.Trace (M := Unit) (Commit := HashIn StmtB CommitB StmtR CommitR)
    (Resp := Out × Chal) (Chal := Chal)

/-- VCV-io's fork point of a joint trace (`FiatShamir.Fork.forkPoint`): the position of the
forgery's hash input `((), S.hashB o)` in the live query log, when the trace is verified and the
position is `≤ qH`; `none` otherwise. -/
abbrev jForkPoint (qH : ℕ) (x : JTrace StmtB CommitB StmtR CommitR Chal Out) :
    Option (Fin (qH + 1)) :=
  FiatShamir.Fork.forkPoint (M := Unit) (Commit := HashIn StmtB CommitB StmtR CommitR)
    (Resp := Out × Chal) (Chal := Chal) qH x

variable [SampleableType Chal]

/-- The wrapped joint run (VCV-io's `runTrace` of `jointAdv`): the prover and the two verifier
queries against the lazily sampled random oracle, with the cache, the live query log (the cache
misses, in order) and `verified` (`o` is accepted with the cached `B` challenge). -/
noncomputable def runJ (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal) (JTrace StmtB CommitB StmtR CommitR Chal Out) :=
  FiatShamir.Fork.runTrace (jointSigma S) unitRel Unit (jointAdv S P) ()

end joint

end Jx

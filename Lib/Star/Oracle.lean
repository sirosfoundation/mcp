-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Setting
import VCVio.CryptoFoundations.FiatShamir.Sigma.Fork

/-!
# 0.2 Oracle: the prover's oracles and the honest experiment (`ε`)

A prover is an `OracleComp` with uniform coins (`unifSpec`) and one random oracle with input type
`H`, returning an output `o`. The honest experiment `starVerifyRun` runs the prover against a
lazily sampled random oracle (a cache; a fresh uniform challenge on a miss), then the `m`
verifiers of `o` against the same oracle, in the order `i = 0, …, m − 1`, and returns whether `o`
is accepted (`StarSetting.accepts`). Its probability of `true` is `ε`.

As in Jx (`Jx/Oracle.lean`, branch `main`), the oracle implementation is VCV-io's
(`FiatShamir.Fork.unifForward`, `FiatShamir.Fork.roImpl`), which keys the oracle by `M × Commit`;
here `M := Unit` and `Commit := H`, so the prover's oracle is renamed along `x ↦ ((), x)`
(`liftProver`). `liveRun` is the experiment with its final oracle state (the cache and the
chronological list of cache-miss inputs); the positional run of `Star/PosRun.lean` answers the
challenge oracle of this same computation by position.

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Star

/-- Run `f 0, f 1, …, f (n − 1)`, in this order, and return their results. -/
def seqFin {M : Type → Type} [Monad M] {β : Type} : {n : ℕ} → (Fin n → M β) → M (Fin n → β)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
      let a ← f 0
      let rest ← seqFin fun i => f i.succ
      pure (Fin.cons a rest)

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- The prover's oracles: uniform coins and the one random oracle. -/
abbrev ProverSpec (H Chal : Type) := unifSpec + (H →ₒ Chal)

/-- VCV-io's form of the same oracles: the random oracle keyed by `M × Commit` with `M := Unit`
and `Commit := H`. -/
abbrev VSpec (H Chal : Type) := unifSpec + (Unit × H →ₒ Chal)

/-- Rename the random oracle's inputs from `x` to `((), x)`; uniform queries are unchanged. -/
def liftImpl : QueryImpl (ProverSpec H Chal) (OracleComp (VSpec H Chal)) :=
  fun t => match t with
    | .inl n => liftM ((VSpec H Chal).query (.inl n))
    | .inr x => liftM ((VSpec H Chal).query (.inr ((), x)))

/-- The prover against VCV-io's form of the oracles. -/
def liftProver {α : Type} (P : OracleComp (ProverSpec H Chal) α) :
    OracleComp (VSpec H Chal) α :=
  simulateQ liftImpl P

/-- One complete run before any oracle is implemented: the prover `P`, giving `o`, then the `m`
verifier hash queries `S.hashOf i o` for `i = 0, …, m − 1`, in order. Returns `o` and the
answers `ω`. -/
def proveVerify (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) : OracleComp (VSpec H Chal) (Out × (Fin m → Chal)) :=
  do
    let o ← liftProver P
    let ω ← seqFin fun i => (liftM ((VSpec H Chal).query (.inr ((), S.hashOf i o))) :
      OracleComp (VSpec H Chal) Chal)
    pure (o, ω)

/-- `proveVerify` against the lazily sampled random oracle (VCV-io's `unifForward + roImpl`,
from the empty cache and log), with the final oracle state. Every cache miss asks the wrapped
oracle `Sum.inr ()` for a fresh challenge and appends its input to the log. -/
noncomputable def liveRun [DecidableEq H] (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal)
      ((Out × (Fin m → Chal)) × FiatShamir.Fork.SimState Unit H Chal) :=
  (simulateQ (FiatShamir.Fork.unifForward Unit H Chal + FiatShamir.Fork.roImpl Unit H Chal)
    (proveVerify S P)).run (∅, [])

/-- **The honest experiment** (`ε := Pr{let b ← starVerifyRun S P}[b = true]`):
1. Run `P` against a lazily sampled random oracle: a cache, with a fresh uniform challenge (the
   wrapped oracle `Sum.inr ()`) on a miss.
2. The verifier hashes `hashOf i o` for `i = 0, …, m − 1`, in order, through the same oracle.
3. Return `S.accepts o ω`. -/
noncomputable def starVerifyRun [DecidableEq H] [DecidableEq Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (P : OracleComp (ProverSpec H Chal) Out) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal) Bool :=
  (fun z => S.accepts z.1.1 z.1.2) <$> liveRun S P

end Star

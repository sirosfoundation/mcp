-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import VCVio.CryptoFoundations.FiatShamir.Sigma.Fork

/-!
# S0.3 Oracles of the socket's games

The games of S1, S3, S3′ and the unforgeability statement run computations with uniform coins
(`unifSpec`) and one random oracle `D →ₒ R`, possibly with a further game oracle. Three ways of
answering the random oracle:

* `roImpl`: lazily sampled with a cache (the random-oracle model, annex assumption c)), in the
  style of `FiatShamir.Fork.roImpl`. The cache is a function `D → Option R`, its domain the
  points already answered.
* `fnImpl f`: a fixed function `f` (S1 holds for every oracle function).
* `progImpl`: the cache can also be **programmed** (S3′): `program d r` sets `d ↦ r` if `d` is
  not cached and reports whether it was (the bad event of identical-until-bad).

`roImplWith g` extends `roImpl` by a further game oracle `g` (issuance, presentations), answered
by a stateful handler over the same cache.

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Socket

variable {D R : Type} [DecidableEq D] [SampleableType R]

/-- The cache of a lazily sampled random oracle. -/
abbrev Cache (D R : Type) := D → Option R

/-- One random-oracle query against the cache: the cached answer, or a fresh uniform answer that
is cached. -/
def roStep (d : D) : StateT (Cache D R) ProbComp R := do
  match (← get) d with
  | some r => pure r
  | none => do
      let r ← StateT.lift ($ᵗ R)
      modify fun c => Function.update c d (some r)
      pure r

/-- **The lazily sampled random oracle**, with uniform coins passed through. -/
def roImpl : QueryImpl (unifSpec + (D →ₒ R)) (StateT (Cache D R) ProbComp) :=
  fun t => match t with
    | .inl n => StateT.lift (liftM (unifSpec.query n))
    | .inr d => roStep d

/-- The random oracle answered by a fixed function `f`, with uniform coins passed through. -/
def fnImpl (f : D → R) : QueryImpl (unifSpec + (D →ₒ R)) ProbComp :=
  fun t => match t with
    | .inl n => liftM (unifSpec.query n)
    | .inr d => pure (f d)

/-- **Programming** the cache at `d` with `r`: if `d` is not cached, set it and return `false`;
if it is cached, leave the cache and return `true` (the programming collision). -/
def program (d : D) (r : R) : StateT (Cache D R) ProbComp Bool := do
  match (← get) d with
  | some _ => pure true
  | none => do
      modify fun c => Function.update c d (some r)
      pure false

/-- The random oracle with a further game oracle `spec'`, answered by `g` over the same
cache. -/
def roImplWith {ι' : Type} {spec' : OracleSpec ι'}
    (g : QueryImpl spec' (StateT (Cache D R) ProbComp)) :
    QueryImpl (unifSpec + (D →ₒ R) + spec') (StateT (Cache D R) ProbComp) :=
  fun t => match t with
    | .inl t => roImpl t
    | .inr t => g t

/-- Run `oa` against the lazily sampled oracle from the empty cache, keeping its output. -/
def runRO {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) : ProbComp α :=
  Prod.fst <$> (simulateQ roImpl oa).run (fun _ => none)

end Socket

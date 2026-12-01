-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Extractor

/-!
# S0.9 The socket extractor (pair slots)

`compatCore acc idx ver compat` is Theorem A's star algorithm (`Star.starCore`) with one change:
a rerun on `Function.update c j x` counts for proof `i` only when its challenge `x` is
**compatible** with the centre's `c j` (`compat i (c j) x`), besides proof `i` being accepted at
`j` with `x`. For slot 1 with the identity view (`compat c x = decide (c ≠ x)`) the pool already
excludes `c j`, and the algorithm is `starCore`.

It reuses `Star.LookupSpec`, `Star.look`, `Star.pool`, `Star.untilFail` and VCV-io's
`Rewinding.collectChildren` (draws without replacement), unchanged.

- `compatTable`: against a fixed table, counted (the form of the table lemma (T′),
  `Socket/Statements/S2Pair.lean`).
- `compatAlg S compat q`: against reruns of Theorem A's positional run `Star.posRun` (unchanged),
  with `acc := Star.accRun S` and `ver` proof `i`'s verifier.
- `socketExtractor S compat P q`: `compatAlg` under VCV-io's fixed-tape reset policy, as
  `Star.starExtractor`.

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Socket

open Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P m' : ℕ} {α : Type}

/-- One child of proof `i`'s round: rerun with position `j` set to `x`; keep `(x, a)` when proof
`i` is good at `j` with `x` and `x` is compatible with the centre's `c j`. -/
def cchild (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
    (compat : Fin m' → Chal → Chal → Bool) (i : Fin m') (c : Fin P → Chal) (j : Fin P)
    (x : Chal) : OracleComp (LookupSpec P Chal α) (Option (Chal × α)) := do
  let a ← look (Function.update c j x)
  pure (if idx i a = some j ∧ ver i a x = true ∧ compat i (c j) x = true then some (x, a)
    else none)

/-- Proof `i`'s pool round with compatibility: draw without replacement from `Chal \ {c j}`
until the first good, compatible child. -/
noncomputable def cpoolRound (idx : Fin m' → α → Option (Fin P))
    (ver : Fin m' → α → Chal → Bool) (compat : Fin m' → Chal → Chal → Bool) (i : Fin m')
    (c : Fin P → Chal) (j : Fin P) : OracleComp (LookupSpec P Chal α) (Option (Chal × α)) :=
  List.head? <$> Rewinding.collectChildren
    (fun n => (liftM (unifSpec.query n) : OracleComp (LookupSpec P Chal α) (Fin (n + 1))))
    (cchild idx ver compat i c j) 1 (pool (c j))

/-- Proof `i`'s round for the base output `b` of the centre `c`. -/
noncomputable def croundAt (idx : Fin m' → α → Option (Fin P))
    (ver : Fin m' → α → Chal → Bool) (compat : Fin m' → Chal → Chal → Bool)
    (c : Fin P → Chal) (b : α) (i : Fin m') :
    OracleComp (LookupSpec P Chal α) (Option (Chal × α)) :=
  match idx i b with
  | some j => cpoolRound idx ver compat i c j
  | none => pure none

/-- **The star algorithm with compatibility.** -/
noncomputable def compatCore [SampleableType Chal] (acc : (Fin P → Chal) → α → Bool)
    (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
    (compat : Fin m' → Chal → Chal → Bool) :
    OracleComp (LookupSpec P Chal α) (Option ((Fin P → Chal) × α × (Fin m' → Chal × α))) := do
  let c ← liftComp ($ᵗ (Fin P → Chal)) (LookupSpec P Chal α)
  let b ← look c
  if acc c b then
    let rs ← untilFail (croundAt idx ver compat c b)
    pure (rs.map fun rs => (c, b, rs))
  else pure none

/-- The algorithm on a table `T`, counted. -/
noncomputable def compatTable [SampleableType Chal] (T : (Fin P → Chal) → α)
    (acc : (Fin P → Chal) → α → Bool) (idx : Fin m' → α → Option (Fin P))
    (ver : Fin m' → α → Chal → Bool) (compat : Fin m' → Chal → Chal → Bool) :
    ProbComp (Option ((Fin P → Chal) × (Fin m' → α)) × ℕ) :=
  (fun z => (z.1.map fun r => (r.1, fun i => (r.2.2 i).2), z.2)) <$>
    (simulateQ (Rewinding.coins (S := ℕ) + Rewinding.counted T)
      (compatCore acc idx ver compat)).run 0

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}

/-- The algorithm against reruns of the positional run. -/
noncomputable def compatAlg [SampleableType Chal] (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (q : ℕ) :
    OracleComp (unifSpec + Rewinding.rerunSpec (Fin (q + m) → Chal) (RunOut m q Out))
      (Option (Out × ((i : Fin m) → Proof i))) :=
  Option.map (fun r => (r.2.1.out, fun i => S.proof i (r.2.2 i).2.out)) <$>
    compatCore (accRun S) (fun i r => r.idx i)
      (fun i r x => (S.fs i).accepts (S.stmt i r.out) (S.proof i r.out) x) compat

/-- **The socket extractor** for the pair slots: `compatAlg` under the fixed-tape reset policy;
it returns the result and the number of complete runs. -/
noncomputable def socketExtractor [DecidableEq H] [Inhabited Chal] [SampleableType Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (compat : Fin m → Chal → Chal → Bool)
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    OracleComp unifSpec (Option (Out × ((i : Fin m) → Proof i)) × ℕ) :=
  Rewinding.fixedTape.attempt (posRun S P q) (compatAlg S compat q)

end Socket

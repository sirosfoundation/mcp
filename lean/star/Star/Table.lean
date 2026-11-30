-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import VCVio.CryptoFoundations.Rewinding.ThresholdRound
import VCVio.OracleComp.Constructions.SampleableType

/-!
# 0.4a The star algorithm, written once

`starCore acc idx ver` is the star algorithm against a black-box rerun oracle
(`LookupSpec P Chal α = unifSpec + Rewinding.rerunSpec (Fin P → Chal) α`): a query on a challenge
vector `c` is one complete run on `c`, answered by its output.

1. Base run: draw the centre `c` uniformly (`$ᵗ`) and rerun it, giving `b`. If `acc c b` fails,
   return `none`.
2. For each proof `i = 0, …, m' − 1`, in order, with `j := idx i b` (`none` if there is none):
   draw `x` uniformly *without replacement* from `Chal \ {c j}`, and rerun
   `Function.update c j x`, until a rerun `a` where proof `i` is good at `j` with `x`
   (`idx i a = some j` and `ver i a x`). That pair `(x, a)` is proof `i`'s result. If the pool
   runs out, return `none`. Only position `j` changes; every other answer stays as in `c`.
3. Stop at the first proof that fails; otherwise return `(c, b, results)`.

The pool round is VCV-io's without-replacement loop `Rewinding.collectChildren` with target `1`
(the round that Attema–Cramer–Kohl's threshold attempt runs after its first child); it draws an
index uniformly from the remaining list and erases it. Each pool has `N − 1` elements, so the
algorithm terminates.

The same `starCore` is run two ways:
* `tableStar` (here): against a fixed table `T`, by VCV-io's counted lookups
  (`Rewinding.coins + Rewinding.counted T`, from counter `0`), so the counter is the number of
  look-ups, the base look-up included. This is the form of the right-hand side of
  `Rewinding.ResetPolicy.attempt_eagerTable`.
* `starAlg` (`Star/Extractor.lean`): as the algorithm of `Rewinding.ResetPolicy.attempt` against
  frozen reruns of `posRun`.

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Star

/-- The rerun oracle: the algorithm's own coins, and complete runs on challenge vectors. -/
abbrev LookupSpec (P : ℕ) (Chal α : Type) := unifSpec + Rewinding.rerunSpec (Fin P → Chal) α

/-- Run `round 0, …, round (n − 1)`, in this order, and stop at the first `none`. -/
def untilFail {ι : Type} {spec : OracleSpec ι} {β : Type} :
    {n : ℕ} → (Fin n → OracleComp spec (Option β)) → OracleComp spec (Option (Fin n → β))
  | 0, _ => pure (some Fin.elim0)
  | _ + 1, round => do
      match ← round 0 with
      | none => pure none
      | some a => Option.map (fun rest => Fin.cons a rest) <$> untilFail fun i => round i.succ

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P m' : ℕ} {α : Type}

/-- The pool for position value `x₀`: every challenge except `x₀`, without duplicates. -/
noncomputable def pool (x₀ : Chal) : List Chal := (Finset.univ.erase x₀).toList

/-- One complete rerun on `c`. -/
def look (c : Fin P → Chal) : OracleComp (LookupSpec P Chal α) α :=
  liftM ((Rewinding.rerunSpec (Fin P → Chal) α).query c)

/-- One child of proof `i`'s round: rerun with position `j` set to `x`; keep `(x, a)` when the
rerun `a` has proof `i` good at `j` with `x`. -/
def child (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool) (i : Fin m')
    (c : Fin P → Chal) (j : Fin P) (x : Chal) :
    OracleComp (LookupSpec P Chal α) (Option (Chal × α)) := do
  let a ← look (Function.update c j x)
  pure (if idx i a = some j ∧ ver i a x = true then some (x, a) else none)

/-- **Proof `i`'s pool round** at position `j`: draw `x` without replacement from
`pool (c j) = Chal \ {c j}` until the first good child; `none` if the pool runs out. -/
noncomputable def poolRound (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
    (i : Fin m') (c : Fin P → Chal) (j : Fin P) :
    OracleComp (LookupSpec P Chal α) (Option (Chal × α)) :=
  List.head? <$> Rewinding.collectChildren
    (fun n => (liftM (unifSpec.query n) : OracleComp (LookupSpec P Chal α) (Fin (n + 1))))
    (child idx ver i c j) 1 (pool (c j))

/-- Proof `i`'s round for the base output `b` of the centre `c`, at its position `idx i b`. -/
noncomputable def roundAt (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
    (c : Fin P → Chal) (b : α) (i : Fin m') :
    OracleComp (LookupSpec P Chal α) (Option (Chal × α)) :=
  match idx i b with
  | some j => poolRound idx ver i c j
  | none => pure none

/-- **The star algorithm** against the rerun oracle. Returns the centre `c`, the base output
`b`, and for each proof `i` the pair `(x, a)` of its successful rerun on
`Function.update c (idx i b) x`. -/
noncomputable def starCore [SampleableType Chal] (acc : (Fin P → Chal) → α → Bool)
    (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool) :
    OracleComp (LookupSpec P Chal α) (Option ((Fin P → Chal) × α × (Fin m' → Chal × α))) := do
  let c ← liftComp ($ᵗ (Fin P → Chal)) (LookupSpec P Chal α)
  let b ← look c
  if acc c b then
    let rs ← untilFail (roundAt idx ver c b)
    pure (rs.map fun rs => (c, b, rs))
  else pure none

/-- **The star algorithm on a table** `T`: `starCore` with every rerun replaced by a look-up in
`T`, counted (the base look-up counts even when it is rejected). Returns the centre and, per
proof, the rerun output, with the number of look-ups. -/
noncomputable def tableStar [SampleableType Chal] (T : (Fin P → Chal) → α)
    (acc : (Fin P → Chal) → α → Bool) (idx : Fin m' → α → Option (Fin P))
    (ver : Fin m' → α → Chal → Bool) : ProbComp (Option ((Fin P → Chal) × (Fin m' → α)) × ℕ) :=
  (fun z => (z.1.map fun r => (r.1, fun i => (r.2.2 i).2), z.2)) <$>
    (simulateQ (Rewinding.coins (S := ℕ) + Rewinding.counted T) (starCore acc idx ver)).run 0

end Star

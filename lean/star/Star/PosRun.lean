-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Oracle

/-!
# 0.3 The positional run

`posRun S P q c` is one complete run, the prover and then the `m` verifier queries, with the
fresh random-oracle answers taken by position from a challenge vector `c : Fin (q + m) → Chal`:

* It is the computation of the honest experiment, `liveRun S P` (`Star/Oracle.lean`): VCV-io's
  lazily sampled oracle `unifForward + roImpl`, whose state is the cache and the chronological
  list of fresh (cache-miss) inputs. A repeated query is answered from the cache; a fresh query
  asks the wrapped challenge oracle `Sum.inr ()` once and appends its input to the list.
* `posImpl c` answers that wrapped oracle. Its state is the fresh-query counter `t`: the `t`-th
  fresh query gets `c t`; coins pass through to `unifSpec`.
* Beyond `q + m` fresh queries `posImpl` answers `default`. Under the query bound of the
  statements (at most `q` prover queries, plus the `m` verifier queries) this never happens.
* `idx i` is the position of `hashOf i o` in the list of fresh queries, when that position is
  below `q + m`, and `none` otherwise. After the verifier's query the input is always in the list
  (a miss appends it; a hit means an earlier miss did), and the answer it got is `c (idx i)`.

The prover's coins come from `unifSpec`; the reset policy (`Rewinding.fixedTape`) freezes them
across reruns.

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- A complete run's output `out` and, for each proof `i`, the position of the fresh query that
answered `hashOf i out` (`none` if there is none within `q + m`). -/
structure RunOut (m q : ℕ) (Out : Type) where
  /-- The prover's output. -/
  out : Out
  /-- The position of proof `i`'s hash input among the fresh queries. -/
  idx : Fin m → Option (Fin (q + m))

/-- The answer to the `t`-th fresh query: `c t`, or `default` beyond the vector. -/
def posAnswer [Inhabited Chal] {n : ℕ} (c : Fin n → Chal) (t : ℕ) : Chal :=
  if h : t < n then c ⟨t, h⟩ else default

/-- The positional implementation of the wrapped oracle: coins pass through to `unifSpec`; the
challenge oracle answers its `t`-th query (`t` is the state) with `posAnswer c t`. -/
def posImpl [Inhabited Chal] {n : ℕ} (c : Fin n → Chal) :
    QueryImpl (FiatShamir.Fork.wrappedSpec Chal) (StateT ℕ ProbComp) :=
  fun t => match t with
    | .inl k => StateT.lift (liftM (unifSpec.query k))
    | .inr () => do
        let t ← get
        set (t + 1)
        pure (posAnswer c t)

/-- The position of `x` in the list of fresh inputs, when it is below `n`. -/
def posIdx [DecidableEq H] {n : ℕ} (log : List (Unit × H)) (x : H) : Option (Fin n) :=
  match log.idxOf? ((), x) with
  | some k => if h : k < n then some ⟨k, h⟩ else none
  | none => none

/-- Read a run's output and positions from the result of `liveRun`: `o` and the final list of
fresh inputs. -/
def runOut [DecidableEq H] (S : StarSetting m Stmt Proof Commit H Chal Out) (q : ℕ)
    (z : (Out × (Fin m → Chal)) × FiatShamir.Fork.SimState Unit H Chal) : RunOut m q Out where
  out := z.1.1
  idx i := posIdx z.2.2 (S.hashOf i z.1.1)

/-- **The positional run**: `liveRun S P` with the `t`-th fresh query answered by `c t`, from
counter `0`; returns the output and the positions of the `m` verifier hash inputs. -/
noncomputable def posRun [DecidableEq H] [Inhabited Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) (c : Fin (q + m) → Chal) :
    OracleComp unifSpec (RunOut m q Out) :=
  (fun z => runOut S q z.1) <$> (simulateQ (posImpl c) (liveRun S P)).run 0

/-- Proof `i` of a run is accepted using position `j`: its hash input was answered at `j`, and
the proof verifies with `c j`. -/
def goodAt [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    (c : Fin (q + m) → Chal) (i : Fin m) (j : Fin (q + m)) (r : RunOut m q Out) : Bool :=
  decide (r.idx i = some j) && (S.fs i).accepts (S.stmt i r.out) (S.proof i r.out) (c j)

/-- The run is accepted: `ok`, and every proof is accepted at its own position. -/
def accRun [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    (c : Fin (q + m) → Chal) (r : RunOut m q Out) : Bool :=
  S.ok r.out && (List.finRange m).all fun i =>
    match r.idx i with | some j => goodAt S c i j r | none => false

end Star

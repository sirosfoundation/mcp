-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.PosRun
import Star.Table
import VCVio.CryptoFoundations.Rewinding.FixedTape

/-!
# 0.4b The star extractor

`starAlg S q` is the star algorithm `starCore` (`Star/Table.lean`) for the setting `S`:
* the reruns are runs of `posRun` (an output `r : RunOut m q Out`);
* `acc := accRun S` (`ok`, and every proof accepted at its own position);
* `idx i r := r.idx i`, and `ver i r x` is proof `i`'s verifier on `r.out` with challenge `x`, so
  a rerun on `Function.update c j x` is good for proof `i` exactly when
  `goodAt S (Function.update c j x) i j r` holds.

It returns the base output `o` and, for each proof `i`, the proof `i` of that proof's successful
rerun. `starExtractor` runs it against frozen reruns of `posRun` under VCV-io's fixed-tape reset
policy, which freezes the prover's coins, and returns the number of complete runs with it.

Definitions only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- **The star algorithm** against reruns of `posRun`. -/
noncomputable def starAlg [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (q : ℕ) :
    OracleComp (unifSpec + Rewinding.rerunSpec (Fin (q + m) → Chal) (RunOut m q Out))
      (Option (Out × ((i : Fin m) → Proof i))) :=
  Option.map (fun r => (r.2.1.out, fun i => S.proof i (r.2.2 i).2.out)) <$>
    starCore (accRun S) (fun i r => r.idx i)
      (fun i r x => (S.fs i).accepts (S.stmt i r.out) (S.proof i r.out) x)

/-- **The star extractor**: `starAlg` against frozen reruns of `posRun`, under the fixed-tape
reset policy, which freezes the prover's coins. It returns the result and the number of complete
runs. -/
noncomputable def starExtractor [DecidableEq H] [DecidableEq Chal] [Fintype Chal]
    [Inhabited Chal] [SampleableType Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    OracleComp unifSpec (Option (Out × ((i : Fin m) → Proof i)) × ℕ) :=
  Rewinding.fixedTape.attempt (posRun S P q) (starAlg S q)

/-- Expected number of complete runs. -/
noncomputable def expRuns {α : Type} (mx : OracleComp unifSpec (α × ℕ)) : ℝ≥0∞ :=
  ∑' n : ℕ, (n : ℝ≥0∞) * Pr{let k ← Prod.snd <$> mx}[k = n]

end Star

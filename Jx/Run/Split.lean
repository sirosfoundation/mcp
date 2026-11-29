-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.Run.LiftBound
import Jx.Run.CacheLog

/-!
# 1.3 The wrapped run split at its last query

The wrapped run `runJ` is the run of `jPre` (the prover and the `R` query) against the lazily
sampled oracle from the empty state (`preRun`), followed by the `B` query and the trace
(`finishJ`), whose `verified` flag is `S.accepts o ωB ωR` with the answer `ωB` of the `B` query
(`runJ_eq`). Since `jointVerifyRun` makes the same queries in the same order, it is the
`verified` flag of `runJ` (`jointVerifyRun_eq`).
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

section joint

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal]

/-- The run of `jPre` against the lazily sampled oracle from the empty state. -/
noncomputable def preRun (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal)
      ((Out × Chal) × FiatShamir.Fork.simSt Unit (HashIn StmtB CommitB StmtR CommitR) Chal) :=
  (simulateQ (RO.impl Unit (HashIn StmtB CommitB StmtR CommitR) Chal) (jPre S P)).run (∅, [])

/-- The rest of the wrapped run from state `st` after `jPre` returned `(o, ωR)`: the `B` query
(answer `ωB`) and the trace, with `verified := S.accepts o ωB ωR`. -/
noncomputable def finishJ (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (o : Out) (ωR : Chal)
    (st : FiatShamir.Fork.simSt Unit (HashIn StmtB CommitB StmtR CommitR) Chal) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal)
      (JTrace StmtB CommitB StmtR CommitR Chal Out) := do
  let z ← (FiatShamir.Fork.roImpl Unit (HashIn StmtB CommitB StmtR CommitR) Chal
    ((), S.hashB o)).run st
  pure { forgery := ((), (S.hashB o, (o, ωR)))
         advCache := ∅
         roCache := z.2.1
         queryLog := z.2.2
         verified := S.accepts o z.1 ωR }

variable [Inhabited Out] [Inhabited Chal] [SampleableType Chal]

/-- **The wrapped run, split at its last query.** -/
theorem runJ_eq (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) :
    runJ S P = preRun S P >>= fun z => finishJ S z.1.1 z.1.2 z.2 := by
  simp only [runJ, FiatShamir.Fork.runTrace, jointAdv, preRun, jPre, finishJ, simulateQ_bind,
    StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  refine bind_congr fun z => bind_congr fun w => ?_
  rcases w with ⟨ωR, cache, log⟩
  cases hc : cache ((), S.hashB z.1) <;>
    simp [FiatShamir.Fork.roImpl, hc, jointSigma, StateT.run_bind, StateT.run_get,
      StateT.run_set, monad_norm]

/-- **The joint acceptance experiment is the `verified` flag of the wrapped run.** -/
theorem jointVerifyRun_eq (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) :
    jointVerifyRun S P = (fun t => t.verified) <$> runJ S P := by
  rw [runJ_eq]
  simp [jointVerifyRun, preRun, jPre, finishJ, StateT.run'_eq, simulateQ_bind, StateT.run_bind,
    monad_norm]

end joint

end Jx

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.Run.Verified

/-!
# 2.2a The first fork: bound in the fork-point probability

`forkB` is VCV-io's replay fork of the wrapped run `runJ = runTrace (jointSigma S) unitRel Unit
(jointAdv S P) ()` at `forkPoint`, so VCV-io's `FiatShamir.Fork.replayForkingBound` applies at our
types, with the trivial postcondition and the reachability `runTrace_forkPoint_CfReachable`
(`forkBAccBound`).
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal] [Fintype Chal]

/-- **First fork, bound in the fork-point probability** (`forkBAccBoundStatement`). -/
theorem forkBAccBound (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    forkBAccBoundStatement S := by
  intro P qH
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  have h := FiatShamir.Fork.replayForkingBound (jointSigma S) unitRel Unit (jointAdv S P) qH ()
    (fun _ _ => True) (fun _ => trivial)
    (FiatShamir.Fork.runTrace_forkPoint_CfReachable (jointSigma S) unitRel Unit (jointAdv S P)
      qH ())
  refine le_trans h (probEvent_mono fun r _ hr => ?_)
  obtain ⟨x₁, x₂, -, -, -, rfl, -⟩ := hr
  rfl

end Jx

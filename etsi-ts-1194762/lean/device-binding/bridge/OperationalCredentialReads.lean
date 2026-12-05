-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OperationalSourceXmd

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd

theorem evalVerifierReads_bind {A B : Type} (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (first : OracleComp VerifierReads A) (next : A → OracleComp VerifierReads B) :
    evalVerifierReads table shake (first >>= next) =
      evalVerifierReads table shake (next (evalVerifierReads table shake first)) := by
  simp only [evalVerifierReads, simulateQ_bind]
  rfl

abbrev SourceXmdJob := ByteArray × ByteArray

/-- Acquire each message and DST pair through the original public SHA
    port. The memo tables retain first-match ordering across jobs. -/
def sourceXmdJobs : VerifierReadAlists → List SourceXmdJob → OracleComp VerifierReads VerifierReadAlists
  | cache, [] => pure cache
  | cache, (message,dst) :: jobs => do
    let words ← sourceXmdReadTrace message dst
    sourceXmdJobs (cache.append (verifierReadAlists words)) jobs

def fixedSourceXmdJobs (table : ByteArray → BindingDigest) :
    VerifierReadAlists → List SourceXmdJob → VerifierReadAlists
  | cache, [] => cache
  | cache, (message,dst) :: jobs =>
    fixedSourceXmdJobs table (cache.append (verifierReadAlists (fixedSourceXmdReadTrace table message dst))) jobs

theorem sourceXmdJobs_eval (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (cache : VerifierReadAlists) (jobs : List SourceXmdJob) :
    evalVerifierReads table shake (sourceXmdJobs cache jobs) = fixedSourceXmdJobs table cache jobs := by
  induction jobs generalizing cache with
  | nil => rfl
  | cons job jobs ih =>
    obtain ⟨msg, dst⟩ := job
    rw [sourceXmdJobs, fixedSourceXmdJobs, evalVerifierReads_bind, sourceXmdReadTrace_eval]
    exact ih _

/-- The static schema and XMD jobs are computed from the original
    request and parse. Challenge jobs use the resulting actual BBS domain
    and OCTETS disclosure replies. -/
structure SourceCredentialReadPlan where
  schemaKeys : List (List UInt8)
  setup : List SourceXmdJob
  challenge : VerifierReadAlists → List SourceXmdJob

def sourceCredentialReads (plan : SourceCredentialReadPlan) (cache : VerifierReadAlists) :
    OracleComp VerifierReads VerifierReadAlists := do
  let withSchema ← SourceReaderStep.readBatch cache plan.schemaKeys []
  let withSetup ← sourceXmdJobs withSchema plan.setup
  sourceXmdJobs withSetup (plan.challenge withSetup)

def fixedSourceCredentialReads (plan : SourceCredentialReadPlan)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (cache : VerifierReadAlists) :
    VerifierReadAlists :=
  let withSchema := SourceReaderStep.fixedBatch table shake cache plan.schemaKeys []
  let withSetup := fixedSourceXmdJobs table withSchema plan.setup
  fixedSourceXmdJobs table withSetup (plan.challenge withSetup)

theorem sourceCredentialReads_eval (plan : SourceCredentialReadPlan)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (cache : VerifierReadAlists) :
    evalVerifierReads table shake (sourceCredentialReads plan cache) =
      fixedSourceCredentialReads plan table shake cache := by
  unfold sourceCredentialReads fixedSourceCredentialReads
  simp only [evalVerifierReads_bind, SourceReaderStep.readBatch_eval, sourceXmdJobs_eval]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.sourceCredentialReads_eval

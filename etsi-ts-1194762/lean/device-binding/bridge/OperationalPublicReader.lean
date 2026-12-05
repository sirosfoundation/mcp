-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.VerifierReadTrace

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd

/-- The two query batches and the completed result of a byte-table
    source verifier transition. A completed rejection is a result too. -/
inductive SourceReaderStep (Result : Type) where
  | need (sha shake : List (List UInt8))
  | done (result : Result)

namespace SourceReaderStep

private def requested (sha shake : List (List UInt8)) : List VerifierReads.Domain :=
  sha.map (fun key => .inl ⟨key.toArray⟩) ++ shake.map (fun key => .inr ⟨key.toArray⟩)

private def readQuery (query : VerifierReads.Domain) : OracleComp VerifierReads ((q : VerifierReads.Domain) × VerifierReads.Range q) := do
  let value ← VerifierReads.query query
  pure ⟨query, value⟩

private def readQueries (queries : List VerifierReads.Domain) : OracleComp VerifierReads VerifierReads.QueryLog :=
  queries.mapM readQuery

private theorem readQueries_eval (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (queries : List VerifierReads.Domain) :
    evalVerifierReads table shake (readQueries queries) =
      queries.map (fun q => ⟨q, verifierReadAnswer table shake q⟩) := by
  induction queries with
  | nil => rfl
  | cons q qs ih =>
    cases q <;>
      simp only [readQueries, readQuery, evalVerifierReads, verifierReadAnswer, List.mapM_cons, List.map_cons,
        simulateQ_bind, simulateQ_pure, simulateQ_spec_query, pure_bind] at ih ⊢ <;>
      rw [ih] <;> rfl

/-- Load the two announced byte batches from their original public
    oracle ports. Earlier first matches always take precedence. -/
def readBatch (cache : VerifierReadAlists) (sha shake : List (List UInt8)) :
    OracleComp VerifierReads VerifierReadAlists := do
  let replies ← readQueries (requested sha shake)
  pure (cache.append (verifierReadAlists replies))

/-- The exact byte-table state after that batch on a fixed world. -/
def fixedBatch (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (cache : VerifierReadAlists) (shaKeys shakeKeys : List (List UInt8)) : VerifierReadAlists :=
  cache.append (verifierReadAlists ((requested shaKeys shakeKeys).map (fun q => ⟨q, verifierReadAnswer table shake q⟩)))

theorem readBatch_eval (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (cache : VerifierReadAlists) (shaKeys shakeKeys : List (List UInt8)) :
    evalVerifierReads table shake (readBatch cache shaKeys shakeKeys) = fixedBatch table shake cache shaKeys shakeKeys := by
  have replies := readQueries_eval table shake (requested shaKeys shakeKeys)
  simp only [readBatch, fixedBatch, evalVerifierReads, simulateQ_bind, simulateQ_pure] at *
  rw [replies]
  rfl

variable {Result : Type}

/-- Step the source evaluator's memoized byte-table operations. A driver
    whose query allowance is exhausted keeps the unfinished request
    distinct from a result. -/
def drive (step : VerifierReadAlists → SourceReaderStep Result) :
    Nat → VerifierReadAlists → OracleComp VerifierReads (SourceReaderStep Result)
  | 0, cache => pure (step cache)
  | fuel + 1, cache => do
    match step cache with
    | .done result => pure (.done result)
    | .need sha shake =>
      let next ← readBatch cache sha shake
      drive step fuel next

/-- Evaluate the same transitions on the two fixed public tables. -/
def fixedDrive (step : VerifierReadAlists → SourceReaderStep Result)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    Nat → VerifierReadAlists → SourceReaderStep Result
  | 0, cache => step cache
  | fuel + 1, cache =>
    match step cache with
    | .done result => .done result
    | .need sha keys => fixedDrive step table shake fuel (fixedBatch table shake cache sha keys)

/-- The operational driver and the finite byte-table evaluator agree on
    every fixed public world, including unfinished query requests. -/
theorem drive_eval (step : VerifierReadAlists → SourceReaderStep Result)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (fuel : Nat)
    (cache : VerifierReadAlists) :
    evalVerifierReads table shake (drive step fuel cache) = fixedDrive step table shake fuel cache := by
  induction fuel generalizing cache with
  | zero => rfl
  | succ fuel ih =>
    cases result : step cache with
    | done answer =>
      rw [drive, fixedDrive, result]
      rfl
    | need sha keys =>
      have filled := readBatch_eval table shake cache sha keys
      simp only [drive, fixedDrive, result, evalVerifierReads, simulateQ_bind] at *
      rw [filled]
      exact ih (fixedBatch table shake cache sha keys)

end SourceReaderStep

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.SourceReaderStep.drive_eval

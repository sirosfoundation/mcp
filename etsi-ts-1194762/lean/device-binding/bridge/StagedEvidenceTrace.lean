-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import CommonEvidenceAssembly

/-! The staged reader retains the actual chronological SHA and SHAKE responses. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript SharedShaXmd Socket OracleComp
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

namespace CommonEvidence

namespace Staged

open OracleSpec

variable (sha : ByteArray → BindingDigest) (xof : ByteArray → Prefix128)

private theorem trace_bind {A B : Type} (P : OracleComp VerifierReads A)
    (Q : A → OracleComp VerifierReads B) :
    verifierReadTrace sha xof (P >>= Q) =
      verifierReadTrace sha xof P ++ verifierReadTrace sha xof (Q (evalVerifierReads sha xof P)) := by
  have eq : evalWithAnswerFn (QueryImpl.ofFn (verifierReadAnswer sha xof)) P = evalVerifierReads sha xof P := by
    unfold evalWithAnswerFn evalVerifierReads
    congr 1
  unfold verifierReadTrace
  rw [tableQueryLog_bind, eq]

private theorem trace_map {A B : Type} (P : OracleComp VerifierReads A) (f : A → B) :
    verifierReadTrace sha xof (f <$> P) = verifierReadTrace sha xof P := by
  rw [← bind_pure_comp, trace_bind]
  simp [verifierReadTrace]

private def Retains (cache : VerifierReadAlists) (P : OracleComp VerifierReads VerifierReadAlists) : Prop :=
  evalVerifierReads sha xof P = cache.append (verifierReadAlists (verifierReadTrace sha xof P))

private theorem retains_pure (cache : VerifierReadAlists) : Retains sha xof cache (pure cache) := by
  simp [Retains, verifierReadTrace, verifierReadAlists, VerifierReadAlists.append]
  rfl

private theorem retains_bind {A : Type} {cache : VerifierReadAlists}
    {P : OracleComp VerifierReads A} {Q : A → OracleComp VerifierReads VerifierReadAlists}
    (after : A → VerifierReadAlists)
    (first : after (evalVerifierReads sha xof P) = cache.append (verifierReadAlists (verifierReadTrace sha xof P)))
    (next : ∀ a, Retains sha xof (after a) (Q a)) :
    Retains sha xof cache (P >>= Q) := by
  unfold Retains at *
  rw [evalVerifierReads_bind, trace_bind, next, first]
  simp only [VerifierReadAlists.append, verifierReadAlists, List.filterMap_append, List.append_assoc]

private theorem retain_queries (queries : List VerifierReads.Domain) :
    let P : OracleComp VerifierReads VerifierReads.QueryLog := queries.mapM fun q => do
      let v ← VerifierReads.query q
      pure ⟨q,v⟩
    evalVerifierReads sha xof P = verifierReadTrace sha xof P := by
  induction queries with
  | nil => rfl
  | cons q qs ih =>
    dsimp only at ih ⊢
    rw [List.mapM_cons, evalVerifierReads_bind, trace_bind]
    simp only [trace_bind, evalVerifierReads_bind, ih]
    cases q <;> simp only [verifierReadTrace, tableQueryLog_pure, tableQueryLog_query, List.append_nil,
      List.cons_append, List.nil_append] <;> rfl

private theorem retains_batch (cache : VerifierReadAlists) (left right : List Octets) :
    Retains sha xof cache (SourceReaderStep.readBatch cache left right) := by
  unfold SourceReaderStep.readBatch
  refine retains_bind sha xof (fun rows => cache.append (verifierReadAlists rows)) ?_
    (fun _ => retains_pure sha xof _)
  exact congrArg (fun rows => cache.append (verifierReadAlists rows))
    (retain_queries sha xof (left.map (fun k => (Sum.inl (⟨k.toArray⟩ : ByteArray) : VerifierReads.Domain)) ++ right.map (fun k => (Sum.inr (⟨k.toArray⟩ : ByteArray) : VerifierReads.Domain))))

private theorem xmd_trace (m dst : ByteArray) :
    evalVerifierReads sha xof (sourceXmdReadTrace m dst) =
      verifierReadTrace sha xof (sourceXmdReadTrace m dst) := by
  rw [sourceXmdReadTrace_eval]
  unfold fixedSourceXmdReadTrace sourceXmdReadTrace
  split <;> simp only [verifierReadTrace, tableQueryLog_pure, tableQueryLog_query_bind]
  rfl

private theorem retains_jobs (cache : VerifierReadAlists) (jobs : List SourceXmdJob) :
    Retains sha xof cache (sourceXmdJobs cache jobs) := by
  induction jobs generalizing cache with
  | nil => exact retains_pure sha xof _
  | cons job jobs ih =>
    cases job
    rw [sourceXmdJobs]
    exact retains_bind sha xof (fun rows => cache.append (verifierReadAlists rows))
      (congrArg (fun rows => cache.append (verifierReadAlists rows)) (xmd_trace sha xof _ _)) (fun _ => ih _)

private theorem retains_credentials (cache : VerifierReadAlists) (plan : SourceCredentialReadPlan) :
    Retains sha xof cache (sourceCredentialReads plan cache) := by
  unfold sourceCredentialReads
  refine retains_bind sha xof id (retains_batch sha xof cache _ _) (fun c => ?_)
  exact retains_bind sha xof id (retains_jobs sha xof c _) (fun _ => retains_jobs sha xof _ _)

private theorem retains_fold {A : Type}
    (step : VerifierReadAlists → A → OracleComp VerifierReads VerifierReadAlists)
    (each : ∀ c a, Retains sha xof c (step c a)) (cache : VerifierReadAlists) (items : List A) :
    Retains sha xof cache (items.foldlM step cache) := by
  induction items generalizing cache with
  | nil => exact retains_pure sha xof _
  | cons a rest ih =>
    rw [List.foldlM_cons]
    exact retains_bind sha xof id (each cache a) (fun _ => ih _)

private theorem retains_device (cache : VerifierReadAlists) (plan : SourceDeviceReadPlan) :
    Retains sha xof cache (sourceDeviceReads cache plan) := by
  unfold sourceDeviceReads
  refine retains_bind sha xof (fun r => cache.append (verifierReadAlists r.2)) ?_ ?_
  · rfl
  · rintro ⟨root, rows⟩
    refine retains_fold sha xof _ ?_ _ _
    intro c call
    cases call with
    | sha256 key => exact retains_batch sha xof c [key.data.toList] []
    | shake128 key => exact retains_batch sha xof c [] [key.data.toList]
    | xmd m dst =>
      exact retains_bind sha xof (P := sourceXmdReadTrace m dst)
        (Q := fun rows => pure (c.append (verifierReadAlists rows)))
        (fun rows => c.append (verifierReadAlists rows))
        (congrArg (fun rows => c.append (verifierReadAlists rows)) (xmd_trace sha xof m dst))
        (fun _ => retains_pure sha xof _)

/-- The operational staged acquisition retains exactly the two chronological
alists of the target reader, including the selected preparation repeated at
the end. No call-specific coverage premise is required for these tables. -/
theorem acquired_trace {A : Type} (run : StagedFullSourceProgram A) (target : A → ByteArray)
    (registered : run.registered = true) :
    run.fixedAcquire sha xof =
      verifierReadAlists (verifierReadTrace sha xof (run.readTarget target)) := by
  have acquired : Retains sha xof ⟨[],[]⟩ run.acquire := by
    unfold StagedFullSourceProgram.acquire
    exact retains_bind sha xof id (retains_credentials sha xof _ _)
      (fun _ => retains_fold sha xof _ (retains_device sha xof) _ _)
  unfold Retains at acquired
  rw [run.acquire_eval] at acquired
  rw [StagedFullSourceProgram.readTarget, trace_map, StagedFullSourceProgram.read,
    ite_eq_left registered, trace_map]
  simpa only [VerifierReadAlists.append, List.nil_append] using acquired

end Staged


end CommonEvidence
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

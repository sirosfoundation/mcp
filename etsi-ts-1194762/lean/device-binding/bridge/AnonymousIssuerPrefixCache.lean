-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerJointHistory
import DeviceBinding.AnonymousRegisteredIssuerPhysicalPrefixGame

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace JointRegistration

variable {A : Type}

/-- The public pre-nonce trace is reverse chronological. Recording
after setup changes only the tail, even for repeated query addresses. -/
theorem record_append (P : OracleComp MixedPublicReads A) (prior tail : List PrefixHashRead) :
    recordPrefixFrom P (prior ++ tail) =
      (fun z => (z.1,z.2 ++ tail)) <$> recordPrefixFrom P prior := by
  induction P using OracleComp.inductionOn generalizing prior with
  | pure _ => simp [recordPrefixFrom]
  | query_bind q cont ih =>
    rw [recordPrefixFrom_query,recordPrefixFrom_query,map_bind]
    refine bind_congr fun w => ?_
    have h : recordPrefixRead q w (prior ++ tail) = recordPrefixRead q w prior ++ tail := by
      rcases q with (a|a) | a <;> rfl
    rw [h,ih]

theorem public_live (P : OracleComp MixedPublicReads A) (prior : List PrefixHashRead)
    (sha : Cache) (shake : LocalShakeCache) (ok : PrefixCacheAgrees prior sha shake)
    {out : ((A × List PrefixHashRead) × Cache) × LocalShakeCache}
    (seen : out ∈ support (evalMixed
      (simulateQ (labelMixedPort (replayAddress 0)) (recordPrefix P)) sha shake)) :
    PrefixCacheAgrees (out.1.1.2 ++ prior) out.1.2 out.2 := by
  refine recordedPrefix_live_agrees P prior sha shake ok
    (out := (((out.1.1.1,out.1.1.2 ++ prior),out.1.2),out.2)) ?_
  have h := record_append P [] prior
  rw [List.nil_append] at h
  rw [h,simulateQ_map,evalMixed_map,support_map]
  exact ⟨out,seen,rfl⟩

private theorem evalMixed_coins (P : ProbComp A) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (liftComp P MixedPublicReads) sha shake = (fun a => ((a,sha),shake)) <$> P := by
  have liftRaw : Signing.ReplayAuxiliary.embed (Aux := ShakePort) (liftComp P Raw) =
      liftComp P MixedPublicReads := by
    induction P using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind q cont ih =>
      simp only [liftComp_bind]
      change Signing.ReplayAuxiliary.embed (Aux := ShakePort) ((Raw.query (.inl q) : OracleComp Raw _) >>= _) =
        (MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads _) >>= _
      simp only [Signing.ReplayAuxiliary.embed, simulateQ_bind, simulateQ_spec_query] at ih ⊢
      exact bind_congr fun a => ih a
  rw [← liftRaw, evalMixed_raw, rawRun_coins, Functor.map_map]

private theorem labeledCoins (label : ByteArray → ByteArray) (P : ProbComp A) :
    simulateQ (labelMixedPort label) (liftComp P MixedPublicReads) = liftComp P MixedPublicReads := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [liftComp_bind]
    change simulateQ _ ((MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads _) >>= _) =
      (MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads _) >>= _
    rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun a => ih a

variable {honest controlled L width limbs : Nat} {G1 State Nonce : Type} [SampleableType Nonce]
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)

local notation "Setup" => SetupContext schema I.PK G1 Nonce State honest controlled
local notation "Captured" => Option (PublicPrefix schema I.PK G1 State honest controlled × Nonce) × List PrefixHashRead

private theorem registeredSetupRecorded_agrees (pub : Fin honest → PublicKey)
    (prior : List PrefixHashRead) (init : Cache) (ok : PrefixCacheAgrees prior init (fun _ => none))
    {out : (Captured × SharedShaXmd.Cache) × LocalShakeCache}
    (seen : out ∈ support (evalMixed
      (simulateQ (labelMixedPort (replayAddress 0)) (registeredSetupRecorded I schema choose pre pub))
      init (fun _ => none))) :
    PrefixCacheAgrees (out.1.1.2 ++ prior) out.1.2 out.2 := by
  simp only [registeredSetupRecorded, simulateQ_bind, evalMixed_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨⟨⟨prepared,reads⟩,sha⟩,shake⟩, supported, done⟩ := seen
  have reached := public_live (publicPrefix I schema choose pre pub) prior init (fun _ => none) ok supported
  cases prepared with
  | none =>
    simp only [simulateQ_pure, evalMixed, StateT.run_pure, support_pure, Set.mem_singleton_iff] at done
    subst out
    exact reached
  | some p =>
    rw [simulateQ_bind, evalMixed_bind, mem_support_bind_iff] at done
    obtain ⟨z,draw,done⟩ := done
    rw [labeledCoins,evalMixed_coins,support_map] at draw
    obtain ⟨nonce,_,rfl⟩ := draw
    simp only [simulateQ_pure, evalMixed, StateT.run_pure, support_pure, Set.mem_singleton_iff] at done
    subst out
    exact reached

/-- At every reached result of the physical setup, the two public caches
agree with the captured reads and the signer logs are preserved. -/
theorem registered_live (pub : Fin honest → PublicKey) (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (prior : List PrefixHashRead) (init : Cache) (ok : PrefixCacheAgrees prior init (fun _ => none))
    {out : ((Captured × LocalShakeCache) × Logs honest) × SharedShaXmd.Cache}
    (seen : out ∈ support (runPublic
      (MultiUser.run keys (registeredPrefixPortsRecorded I schema choose pre pub) logs) init)) :
    PrefixCacheAgrees (out.1.1.1.2 ++ prior) out.2 out.1.1.2 ∧ out.1.2 = logs := by
  let z := (((out.1.1.1,out.1.2),out.2),out.1.1.2)
  have joined : z ∈ support ((fun v => (((v.1.1.1,v.1.2),v.2),v.1.1.2)) <$>
      runPublic (MultiUser.run keys (registeredPrefixPortsRecorded I schema choose pre pub) logs) init) := by
    rw [support_map]
    exact ⟨out,seen,rfl⟩
  rw [registeredPrefixPortsRecorded, translatedMixed_live,support_map] at joined
  obtain ⟨v,hv,same⟩ := joined
  have agreed := registeredSetupRecorded_agrees I schema choose pre pub prior init ok hv
  have obs : (((v.1.1,v.2),logs),v.1.2) = out :=
    congrArg (fun w : (((Captured × Logs honest) × SharedShaXmd.Cache) × LocalShakeCache) =>
      (((w.1.1.1,w.2),w.1.1.2),w.1.2)) same
  subst out
  exact ⟨agreed,rfl⟩


end JointRegistration
end
end DeviceBinding.AnonymousEnrollment.Search.Runtime

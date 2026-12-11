-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredAcceptedPartners
import DeviceBinding.AnonymousRegisteredReturnedRecord

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)

local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "Captured" => Option (Ctx × Nonce) × List PrefixHashRead
local notation "Stage" => (Captured × LocalShakeCache) × Logs honest
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "Report" => List Row × Bool × Bool

local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
/-- Keep the optional registered evidence and every successful signing call
in the real client's original and replays. -/
noncomputable def registeredEvidenceRun (p : Profile) (S T U V : Nat) : ProbComp (Option E × Logs honest) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (MultiUser.run keys (registeredReplayClient base I v parsed req source schema choose pre
      (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys)) (fun _ => [])) (fun _ => none)

theorem evidenceRun_accountability (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → Obs → Bool) :
    (fun z => z.1.map (registeredAccountabilityOutput base I v schema (fun n => (encode n).val) p valid S T U V check)) <$>
      registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V =
      registeredAccountabilityGame base I v parsed req source schema choose pre wallet (fun n => (encode n).val) p valid S T U V check := by
  simp only [registeredEvidenceRun,registeredAccountabilityGame,map_bind,Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]

theorem evidenceRun_rows (p : Profile) (S T U V : Nat) :
    (fun z => (z.1.map RegisteredEvidence.rows).getD []) <$>
      registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V =
      registeredReplayRowsGame base I v parsed req source schema choose pre wallet encode (fun _ => []) p S T U V := by
  simp only [registeredEvidenceRun,registeredReplayRowsGame,map_bind,Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]

omit [SampleableType Nonce] in
theorem registeredEvidence_oldestAccepted (p : Profile) (st : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (rows : List Row) (e : E) (returned : registeredEvidence base I schema p st n reads rows = some e) :
    ∃ o, e.rows.getLast? = some o ∧ o.1.original.accepted = e.original.accepted := by
  cases h : rows.getLast? with
  | none => simp [registeredEvidence,h] at returned
  | some o =>
    simp [registeredEvidence,h] at returned
    subst e
    exact ⟨o,h,rfl⟩

/-- Acceptance in the frozen game is exactly the acceptance retained on the
oldest replay row. This applies to every actual evidence output, before
the picker or the issuer-log search can succeed or fail. -/
theorem evidenceRun_oldestAccepted (p : Profile) (S T U V : Nat) (e : E) (hist : Logs honest)
    (reached : (some e,hist) ∈ support (registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V)) :
    ∃ o, e.rows.getLast? = some o ∧ o.1.original.accepted = e.original.accepted := by
  unfold registeredEvidenceRun at reached
  rw [mem_support_bind_iff] at reached
  obtain ⟨keys,_,h⟩ := reached
  unfold registeredReplayClient at h
  simp only [MultiUser.run,Signing.Table.run,simulateQ_bind,StateT.run_bind,map_bind,mem_support_bind_iff] at h
  obtain ⟨stage,_,h⟩ := h
  rcases stage with ⟨⟨⟨_ | ⟨ctx,n,reads⟩,sh⟩,past⟩,cache⟩
  · simp [simulateQ_pure,StateT.run_pure] at h
  · simp only [simulateQ_bind,StateT.run_bind,map_bind,mem_support_bind_iff] at h
    obtain ⟨_,_,result,_,h⟩ := h
    simp only [simulateQ_pure,StateT.run_pure,map_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at h
    exact registeredEvidence_oldestAccepted base I schema p ctx n reads _ e h.1.symm

end DeviceBinding.AnonymousEnrollment.Search

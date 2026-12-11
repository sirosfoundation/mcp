-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerEvidenceDistribution

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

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
local notation "Ports" => (unifSpec + SignSpec BLSScalar BlsG1 L)

/-- The forge postprocessor is pure: for every query-cost predicate, its
bound is exactly the bound of the shared issuer challenger program. -/
theorem registeredIssuerForger_queryBudget_iff
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (pk : I.PK) (cost : (unifSpec + SignSpec BLSScalar BlsG1 L).Domain → Prop) (q : Nat) :
    IsQueryBoundP (registeredIssuerForger base I v parsed req source schema choose pre wallet
      encode p S T U V valid check pk) cost q ↔
    IsQueryBoundP (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre
      wallet encode pk p S T U V) cost q := by
  unfold registeredIssuerForger
  rw [isQueryBoundP_map_iff]

/-- The key-exposure postprocessor likewise changes no query cost, for
arbitrary predicates including local uniform draws and BBS sign calls. -/
theorem registeredIssuerKeyer_queryBudget_iff
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (pk : I.PK) (cost : (unifSpec + SignSpec BLSScalar BlsG1 L).Domain → Prop) (q : Nat) :
    IsQueryBoundP (registeredIssuerKeyer base I v parsed req source schema choose pre wallet
      encode p S T U V valid check pk) cost q ↔
    IsQueryBoundP (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre
      wallet encode pk p S T U V) cost q := by
  unfold registeredIssuerKeyer
  rw [isQueryBoundP_map_iff]

/-- Consequently the two adversaries have identical bounds for every
queried oracle class, including the uniform draws that implement public
SHA/SHAKE and local coins in the challenger program. -/
theorem registeredIssuerForger_keyer_queryBudget_iff
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (pk : I.PK) (cost : (unifSpec + SignSpec BLSScalar BlsG1 L).Domain → Prop) (q : Nat) :
    IsQueryBoundP (registeredIssuerForger base I v parsed req source schema choose pre wallet
      encode p S T U V valid check pk) cost q ↔
    IsQueryBoundP (registeredIssuerKeyer base I v parsed req source schema choose pre wallet
      encode p S T U V valid check pk) cost q := by
  exact (registeredIssuerForger_queryBudget_iff base I v parsed req source schema choose pre
    wallet encode p S T U V valid check pk cost q).trans
    (registeredIssuerKeyer_queryBudget_iff base I v parsed req source schema choose pre
      wallet encode p S T U V valid check pk cost q).symm

end DeviceBinding.AnonymousEnrollment.Search

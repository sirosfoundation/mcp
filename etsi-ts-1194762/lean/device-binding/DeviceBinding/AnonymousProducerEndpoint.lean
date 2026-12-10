-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerGame
import DeviceBinding.AnonymousProducerRawCost
import DeviceBinding.AnonymousProducerReadback
import DeviceBinding.AnonymousProducerOriginal

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon

variable {honest controlled L limbs coreCount : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v) (sch : Schema L base.transfer.bx limbs)
variable (encodeNonce : Nonce → ByteArray) (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (issue : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (parseTail : ByteArray → Option DeviceBindingTailBytes)

/-- The scan of the actual returned parsed observations from the original
wallet plus all SHAKE retries has exactly the ordinary native advantage.
The reader, physical histories, final SHA check and score belong to this
one run from setup through the last verification query. -/
theorem registeredScan_probability (p : Profile) (valid : base.transfer.Valid) (T : Nat) :
    Pr{let won ← runMixedPublic (frozenScan (profile := p) base.pedersen v valid
      (pairWallet base I v parsed sch encodeNonce req full choose issue wallet parseTail p T)) (fun _ => none)}[won = true] =
      advantage (scanClient (profile := p) base.pedersen v valid
        (registeredPairProducer base I v parsed sch encodeNonce req full choose issue wallet parseTail p T)) :=
  frozenScan_probability_eq_advantage _ _ _ _

/-- Direct raw SHA budget of the native registered pair producer, including
its original setup, every observed retry, both native reads and all XMD expansion. -/
theorem registeredPairProducer_shaBudget (p : Profile) (T qKeys qIssue h r rNative : Nat) (pub : Fin honest → PublicKey)
    (keysBound : IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (issue pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (source : ∀ p pk n wire, IsQueryBoundP (full p pk n wire) (fun _ => True) r)
    (native : ∀ p out, IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
      (fun _ => True) rNative) :
    IsQueryBoundP (registeredPairProducer base I v parsed sch encodeNonce req full choose issue wallet parseTail p T pub)
      (fun q => q.isRight = true) (3*producerPublicCap qKeys qIssue h r rNative T) :=
  clientProgram_shaBudget _ _ (pairWallet_publicBudget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ keysBound issueBound walletBound source native)

end DeviceBinding.AnonymousEnrollment.MultiUser

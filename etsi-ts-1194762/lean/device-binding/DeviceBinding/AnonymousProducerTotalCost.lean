-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerPublicCost

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (auxCost)

variable {honest controlled L width limbs coreCount : Nat} {G1 PK State Nonce A : Type}

/-- Aggregate public calls of the open producer. The first term covers recorded
registration/issuance reads. The second covers the original wallet, reader and
accepted-message digest; the third covers original-root and original-word reads
and T observed trials with their own digest and root; the fourth covers both
full-reader and native-observer readbacks. -/
def producerPublicCap (qKeys qIssue h r rNative T : Nat) : Nat :=
  ((qKeys + qIssue) + (h + (r+1))) + ((1 + (1 + T*((h+(r+1))+1))) + ((r+rNative)+(r+rNative)))

private theorem mixedCoinsBudget (P : ProbComp A) :
    IsQueryBoundP (liftComp P MixedPublicReads) prefixHashQuery 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    apply isQueryBoundP_bind (m := 0) _ (fun r _ => ih r)
    exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [prefixHashQuery])

variable [SampleableType Nonce] (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)

theorem prepareView_publicBudget (p : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs) (pub : Fin honest → PublicKey)
    (qKeys qIssue h r : Nat) (keysBound : IsQueryBoundP (chooseControlled pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (readBound : ∀ pk n wire, IsQueryBoundP (read p pk n wire) (fun _ => True) r) :
    IsQueryBoundP (prepareView I schema chooseControlled pre p read wallet pub)
      (fun q => publicCost q = true) ((qKeys + qIssue) + (h + (r+1))) := by
  unfold prepareView
  apply isQueryBoundP_bind
  · apply mixedPublicBudget
    rw [← isQueryBoundP_map_iff (f := Prod.fst), recordPrefix_forget]
    exact publicPrefix_budget _ _ _ _ _ _ _ keysBound issueBound
  · rintro ⟨(_ | setup),reads⟩ _
    · exact isQueryBoundP_pure _ _ _
    · rw [← Nat.zero_add (h+(r+1))]
      apply isQueryBoundP_bind (mixedPublicBudget _ _ (mixedCoinsBudget _))
      intro n _
      apply isQueryBoundP_bind (walletCopy_budget _ _ h (indexedPublicBudget _ _ h (walletBound _ _)))
      rintro ⟨pass,logs⟩ _
      exact isQueryBoundP_bind (m := 0) (verifierPublicBudget _ _
        (observationReadBudget _ _ _ _ _ r (readBound _ _ _))) (fun _ _ => isQueryBoundP_pure _ _ _)

variable (base : BbsEphRequest limbs coreCount L) (issuer : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs coreCount L base.transfer issuer base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v) (sch : Schema L base.transfer.bx limbs)
variable (encodeNonce : Nonce → ByteArray) (req : Profile → issuer.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → issuer.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (issue : issuer.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (parseTail : ByteArray → Option DeviceBindingTailBytes)

theorem parsedReadback_budget (p : Profile) (pk : issuer.PK) (nonce wire : ByteArray) (r rNative : Nat)
    (source : IsQueryBoundP (full p pk nonce wire) (fun _ => True) r)
    (native : ∀ out, IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
      (fun _ => True) rNative) :
    IsQueryBoundP (parsedReadback base req full issuer v parsed p pk nonce wire) (fun _ => True) (r+rNative) := by
  apply isQueryBoundP_bind source
  rintro (_ | envelope) _
  · exact isQueryBoundP_pure _ _ _
  · dsimp only
    split
    · exact isQueryBoundP_pure _ _ _
    · exact native _

omit [SampleableType Nonce] in
theorem readPair_publicBudget (view : IndexedReplayView sch issuer.PK Nonce State BlsG1 honest controlled)
    (k : BindingDigest) (w : Prefix128) (wire : ByteArray) (r rNative : Nat)
    (source : ∀ p pk n wire, IsQueryBoundP (full p pk n wire) (fun _ => True) r)
    (native : ∀ p out, IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
      (fun _ => True) rNative) :
    IsQueryBoundP (readPair base issuer v parsed sch encodeNonce req full view k w wire)
      (fun q => publicCost q = true) ((r+rNative)+(r+rNative)) := by
  unfold readPair
  dsimp only
  split
  · exact isQueryBoundP_pure _ _ _
  · apply isQueryBoundP_bind (verifierPublicBudget _ _ (parsedReadback_budget _ _ _ _ _ _ _ _ _ _ _ _
      (source _ _ _ _) (native _)))
    rintro (_ | original) _
    · exact isQueryBoundP_pure _ _ _
    · apply isQueryBoundP_bind (m := 0) (patchedPublicBudget _ _ _ _
        (verifierPublicBudget _ _ (parsedReadback_budget _ _ _ _ _ _ _ _ _ _ _ _ (source _ _ _ _) (native _))))
      rintro (_ | sibling) _ <;> exact isQueryBoundP_pure _ _ _

theorem pairWallet_publicBudget (p : Profile) (T qKeys qIssue h r rNative : Nat) (pub : Fin honest → PublicKey)
    (keysBound : IsQueryBoundP (chooseControlled pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (issue pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (source : ∀ p pk n wire, IsQueryBoundP (full p pk n wire) (fun _ => True) r)
    (native : ∀ p out, IsQueryBoundP (registeredVerifierReads (profile := p) base.pedersen v parsed out)
      (fun _ => True) rNative) :
    IsQueryBoundP (pairWallet base issuer v parsed sch encodeNonce req full chooseControlled issue wallet parseTail p T pub)
      (fun q => publicCost q = true) (producerPublicCap qKeys qIssue h r rNative T) := by
  let reader := encodedRegisteredReader base issuer encodeNonce req full
  have rb (prof pk n wire) : IsQueryBoundP (reader prof pk n wire) (fun _ => True) r := by
    unfold reader encodedRegisteredReader registeredMode1Reader
    rw [isQueryBoundP_map_iff]
    exact source _ _ _ _
  unfold pairWallet producerPublicCap
  apply isQueryBoundP_bind (prepareView_publicBudget _ _ _ _ _ p reader pub _ _ _ _ keysBound issueBound walletBound (rb p))
  rintro (_ | ⟨view,reads⟩) _
  · exact isQueryBoundP_pure _ _ _
  · apply isQueryBoundP_bind (retainedRetries_publicBudget wallet reader parseTail view _ T h r walletBound rb)
    rintro (_ | ⟨k,prior,w,obs⟩) _
    · exact isQueryBoundP_pure _ _ _
    · exact readPair_publicBudget _ _ _ _ _ _ _ _ view k w _ r rNative source native

end DeviceBinding.AnonymousEnrollment.MultiUser

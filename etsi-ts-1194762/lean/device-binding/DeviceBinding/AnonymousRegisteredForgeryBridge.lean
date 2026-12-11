-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedScan
import DeviceBinding.AnonymousRegisteredUnexplainedBound
import DeviceBinding.AnonymousRegisteredPrefixScanCost
import DeviceBinding.AnonymousRegisteredHonestFreshBound

/-! The selected registered witness is tested at its actual enrolled key, exact
retained point and base-address message against the full physical signing log. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

variable {L limbs N honest controlled : Nat} {State Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs) (p : Profile) (valid : base.transfer.Valid)
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "Row" => LayoutRow base × WalletLog honest

/-- A returned recovery contains a registered native search success at the
same issued row and signature. -/
private theorem matchedRecovery_search (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (a b : Obs) (proof : (v.scalar 0).Proof)
    (row : Issuance orig.registry schema) (w : Recovery L limbs)
    (returned : matchedRecovery (profile := p) base.pedersen v valid orig a b (some proof) = some (row,w)) :
    (registeredSearch (profile := p) base.pedersen v valid row.record.publicKey a b).1 = some w.signature := by
  cases h : SharedShaReplay.AuxiliaryCommon.bbsExtract base.pedersen v a proof with
  | key e => simp [matchedRecovery,h] at returned
  | genRel coeffs => simp [matchedRecovery,h] at returned
  | sig ops m A e =>
    cases found : firstIssuedRow orig.issued (v.core.domain ((v.scalar 0).statement a.output)) m with
    | none => simp [matchedRecovery,h,found] at returned
    | some row' =>
      cases scan : (registeredSearch (profile := p) base.pedersen v valid row'.record.publicKey a b).1 with
      | none => simp [matchedRecovery,h,found,scan] at returned
      | some sig =>
        simp [matchedRecovery,h,found,scan] at returned
        obtain ⟨rfl,rfl⟩ := returned
        exact scan


/-- The selected pair gives a public strong-forgery candidate against the
physical full log, with no private key or alternate signer history in the
predicate. The SHA equality is proved separately by the actual-run law. -/
def registeredPhysicalForge (S T U V : Nat) (check : Obs → Bool)
    (z : Option E × Logs honest) : Prop :=
  ∃ e pair, z.1 = some e ∧
    evidencePair base I schema p valid check S T U V e = some pair ∧
    (physicalForgery (profile := p) base.pedersen v valid
      (fun i => e.original.registry.publicKey (.inl i)) (baseAcceptance pair.accepted)
      pair.original pair.sibling z.2).isSome

/-- The actual selected recovery row explains the original at the named
honest owner. A strong-fresh signature passes the full physical scan; a
repeated signature gives a reply at exactly the retained K and base message. -/
theorem matchedHonest_physicalOrPoint (S T U V : Nat) (check : Obs → Bool)
    (e : E) (hist : Logs honest) (z : PickedRows Row p limbs S T U V)
    (accepted : RetainedAcceptance BlsG1 L limbs) (a b : Obs)
    (encode : Nonce → ByteArray) (second : (v.scalar 0).Proof)
    (row : Issuance e.original.registry schema) (w : Recovery L limbs) (who : Fin honest)
    (retained : e.original.accepted = some accepted)
    (selected : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256)) check S T U V e.rows = some z)
    (ha : z.original.1.parsed = some a) (hb : (z.shake.bind fun leg => leg.2.1.parsed) = some b)
    (returned : matchedRecovery (profile := p) base.pedersen v valid
      (byteOriginal encode e.original) a b (some second) = some (row,w))
    (explains : Explains base.pedersen e.original accepted w row)
    (owner : row.owner = .inl who)
    (messageFresh : Signing.MessageFresh (e.original.originalLogs who) accepted.view.target.message) :
    registeredPhysicalForge base I v schema p valid S T U V check (some e,hist) ∨
    registeredPhysicalReplayPoint base I schema (some e,hist) := by
  have search := matchedRecovery_search base I v schema p valid (byteOriginal encode e.original) a b
    second row w returned
  have key : row.record.publicKey = (e.original.registry.publicKey (.inl who)).val := by
    rw [row.publicKey_matches,owner]
  rw [key] at search
  have fits : accepted.SignatureFits (e.original.registry.publicKey (.inl who)).val w.signature := by
    simpa only [row.publicKey_matches, owner] using explains.signature
  by_cases novel : Signing.Fresh (hist who) (replayAddress 0 accepted.view.target.message) w.signature
  · left
    refine ⟨e,⟨accepted,a,b⟩,rfl,?_,?_⟩
    · exact evidencePair_selected base I schema p valid check e accepted z a b retained selected ha hb
    · exact physicalForgery_complete base.pedersen v valid
        (fun i => e.original.registry.publicKey (.inl i)) (baseAcceptance accepted) a b hist
        who w.signature search fits novel
  · right
    refine ⟨e,accepted,who,rfl,retained,messageFresh,?_⟩
    have point := (baseAcceptance_fits accepted (e.original.registry.publicKey (.inl who)).val w.signature).mpr fits
    exact Signing.pointSeen_of_late_repeat p256Generator
      (e.original.registry.publicKey (.inl who)).val
      (fun _ => InnerDigestSigning.p256Representative accepted.digest)
      (baseAcceptance accepted).view.target (hist who) w.signature point.1 novel


/-- The selected issuance certificate connects the physical recovery's
actual first issued row to the honest row named by the accountability event.
Its other branches are the existing six concrete issuer, relation and hash
breaks. -/
theorem pickedIssuance_honestFresh_physical (S T U V : Nat) (check : Obs → Bool)
    (encode : Nonce → AnnexVerifierNonce) (e : E) (hist : Logs honest)
    (z : PickedRows Row p limbs S T U V) (a : Obs)
    (accepted : RetainedAcceptance BlsG1 L limbs) (k : I.K)
    (ext table : ByteArray → BindingDigest) (GT HT : TomPoint)
    (selected : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256)) check S T U V e.rows = some z)
    (center : z.original.1.parsed = some a)
    (issuance : PickedIssuance base I v parsed p (byteOriginal (fun n => (encode n).val) e.original)
      accepted k z a ext table GT HT valid)
    (w : Recovery L limbs)
    (returned : ((registeredAccountabilityOutput base I v schema (fun n => (encode n).val) p valid S T U V
      (fun _ _ => check) e).returned.map Prod.snd) = some w)
    (fresh : RecoveredHonestFresh base.pedersen e.original w) :
    registeredPhysicalForge base I v schema p valid S T U V check (some e,hist) ∨
    registeredPhysicalReplayPoint base I schema (some e,hist) ∨
    PickedBreak base I v parsed schema p valid S T U V
      (byteOriginal (fun n => (encode n).val) e.original) accepted k z a ext table GT HT := by
  obtain ⟨b,bbs,hb,hbb,body⟩ := issuance
  rcases body with ⟨row,w',recovered,explains⟩ | others
  · have ret : (registeredAccountabilityOutput base I v schema (fun n => (encode n).val) p valid S T U V
        (fun _ _ => check) e).returned = some (row,w') := by
      have step : (registeredAccountabilityOutput base I v schema (fun n => (encode n).val) p valid S T U V
          (fun _ _ => check) e).returned =
          selectedRecovery base I v p valid (byteOriginal (fun n => (encode n).val) e.original) z := by
        simp only [registeredAccountabilityOutput,selected]
        rfl
      rw [step,selectedRecovery_read base I v p valid _ z a b bbs center hb hbb]
      exact recovered
    rw [ret] at returned
    have same : w' = w := Option.some.inj returned
    subst w'
    obtain ⟨accepted',entry,who,other,owner,messageFresh⟩ := fresh
    have other' : Explains base.pedersen (byteOriginal (fun n => (encode n).val) e.original)
        accepted' w entry :=
      (byteOriginal_explains base.pedersen (fun n => (encode n).val) e.original accepted' w entry).mpr other
    have sameAccepted : accepted = accepted' :=
      Option.some.inj (explains.retained.symm.trans other'.retained)
    subst accepted'
    have sameOwner : row.owner = .inl who :=
      (row.owner_eq_of_messages_eq entry (explains.fullVector.trans other'.fullVector.symm)).trans owner
    have explainsOriginal : Explains base.pedersen e.original accepted w row :=
      (byteOriginal_explains base.pedersen (fun n => (encode n).val) e.original accepted w row).mp explains
    have main := matchedHonest_physicalOrPoint base I v schema p valid S T U V check e hist z accepted a b
      (fun n => (encode n).val) ((v.scalar 0).proof bbs.output) row w who
      explainsOriginal.retained selected center hb recovered explainsOriginal sameOwner messageFresh
    exact main.elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr ⟨b,bbs,hb,hbb,others⟩)


variable [SampleableType Nonce]

/-- The selected physical scan carries the native registered client's exact
signing budget and adds one public base-address SHA read. -/
theorem pickedScan_budgets (S T U V : Nat) (check : Obs → Bool)
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
    (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
    (encode : Nonce → AnnexVerifierNonce) (pub : Fin honest → PublicKey)
    (qKeys qIssue h s r : Nat)
    (keysBound : IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk nonce wire, IsQueryBoundP (source p pk nonce wire) (fun _ => True) r) :
    let reads := limbs * base.transfer.reps + 18 + nativePaQueries p
    let scan := scanClient (profile := p) base.pedersen v valid
      (basePairProducer (pickedPairProducer base I v parsed req source schema p valid check choose pre
        (fun n => (encode n).val) wallet S T U V)) pub
    IsQueryBoundP scan (fun q => nativeSignCost q = true) (passCount p limbs S T U V * s) ∧
    IsQueryBoundP scan (fun q => q.isRight = true)
      ((qKeys+qIssue)+(passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)+1) := by
  intro reads scan
  change IsQueryBoundP (registeredReplayScan base I schema v parsed req source choose pre wallet
      (fun n => (encode n).val) p valid S T U V (evidencePair base I schema p valid check S T U V) pub)
      (fun q => nativeSignCost q = true) (passCount p limbs S T U V * s) ∧
    IsQueryBoundP (registeredReplayScan base I schema v parsed req source choose pre wallet
      (fun n => (encode n).val) p valid S T U V (evidencePair base I schema p valid check S T U V) pub)
      (fun q => q.isRight = true)
      ((qKeys+qIssue)+(passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)+1)
  exact registeredReplayScan_budgets base I schema v parsed req source choose pre wallet
    (fun n => (encode n).val) p valid S T U V
    (evidencePair base I schema p valid check S T U V) pub
    qKeys qIssue h s r keysBound issueBound walletBound signBound sourceBound

end DeviceBinding.AnonymousEnrollment.Search

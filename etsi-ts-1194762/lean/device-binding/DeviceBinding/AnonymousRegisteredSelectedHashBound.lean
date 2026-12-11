-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSelectedCollisionReport
import DeviceBinding.AnonymousRegisteredRecoveryGame

namespace DeviceBinding.AnonymousEnrollment.Search
open Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning OracleComp OracleSpec AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryTrials Signing.ReplayAuxiliary
set_option maxHeartbeats 1500000
variable {L limbs N width honest controlled : Nat} {Nonce State G1 PK : Type}

variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray) (encode : Nonce → ByteArray)

noncomputable def registeredComparisonList (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (e : Option (RegisteredEvidence schema base I.PK Nonce honest controlled)) : List SelectedComparison :=
  (do let ev ← e
      let z ← pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
        (check ev.original.issuerKey (encode ev.original.nonce)) S T U V ev.rows
      let a ← z.original.1.parsed
      let b ← z.shake.bind fun leg => leg.2.1.parsed
      let bbs ← z.bbs.bind fun leg => leg.2.1.parsed
      pure (selectedComparisons base I v parsed p (pickedViews base p a b z) bbs)).getD []

theorem registeredComparisonList_length (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (e : Option (RegisteredEvidence schema base I.PK Nonce honest controlled)) :
    (registeredComparisonList base I v parsed schema encode p valid S T U V check e).length ≤
      3 + 2 * limbs + 3 * Fintype.card (Option (PARoles p)) := by
  unfold registeredComparisonList
  generalize he : (e >>= _) = result
  cases result with
  | none => simp
  | some qs =>
    obtain ⟨ev,_,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨z,_,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨a,_,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨b,_,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨bbs,_,he⟩ := Option.bind_eq_some_iff.mp he
    cases Option.some.inj he
    exact (selectedComparisons_length ..).le

/-- The selected hash-break alternatives refer to the ordinary audit of
these very registered rows, keeping the SHAKE sibling and BBS sibling distinct. -/
theorem registeredComparison_detects (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (e : RegisteredEvidence schema base I.PK Nonce honest controlled)
    (z : PickedRows (LayoutRow base × WalletLog honest) p limbs S T U V) (a b bbs : Obs)
    (chosen : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (check e.original.issuerKey (encode e.original.nonce)) S T U V e.rows = some z)
    (original : z.original.1.parsed = some a)
    (shake : (z.shake.bind fun leg => leg.2.1.parsed) = some b)
    (second : (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs)
    (H : ByteArray → BindingDigest)
    (hit : selectedCollision base.pedersen v (scheduledRound p) (H ∘ replayAddress 0) parsed
      (pickedViews base p a b z) ∨ SharedShaReplay.ShakeFork.collideAt (H ∘ replayAddress 0)
      (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v a)) :
    simulateQ (Signing.Table.fixed H) (checkSelectedComparisons
        (registeredComparisonList base I v parsed schema encode p valid S T U V check (some e))) = pure true := by
  simp only [registeredComparisonList,bind,Option.bind_some,chosen,original,shake,second,pure,Option.getD_some]
  exact selectedChecks_detect base I v parsed p (pickedViews base p a b z) bbs H hit

variable [SampleableType Nonce]
theorem registeredSelectedCollisions_le (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (qKeys qIssue h s r : Nat)
    (keysBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (full p pk n wire) (fun _ => True) r) :
    let reads := limbs * base.transfer.reps + 18 + nativePaQueries p
    let passes := passCount p limbs S T U V
    let m := 3 + 2 * limbs + 3 * Fintype.card (Option (PARoles p))
    let Q := ((qKeys+qIssue) + (passes*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)) + passes*s + 4*m
    Pr{let hit ← (do let keys ← sampleHonestKeys honest
                     let pub := honestPublicKey ∘ keys
                     let P := MultiUser.run keys
                       (registeredReplayClient base I v parsed req full schema choose pre encode wallet p S T U V pub) (fun _ => [])
                     Signing.Table.run (fun _ => $ᵗ BindingDigest)
                       (P >>= fun z => checkSelectedComparisons
                         (registeredComparisonList base I v parsed schema encode p valid S T U V check z.1)) (fun _ => none))}[hit = true] ≤
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  intro reads passes m Q
  apply prEvent_bind_le_of_forall_le
  intro keys
  let pub := honestPublicKey ∘ keys
  have sha := registeredReplayClient_shaBudget base I schema v parsed req full choose pre wallet encode p S T U V pub
    qKeys qIssue h s r (keysBound pub) issueBound walletBound signBound sourceBound
  have sigs := registeredReplayClient_signBudget base I schema v parsed req full choose pre wallet encode p S T U V pub s signBound
  have rawCost := run_challengerShaBudget keys _ (fun _ => []) _ _ sha sigs
  apply selectedComparisons_birthday _ _ _ _
  · apply IsQueryBoundP.of_imp _ rawCost
    intro q hq
    cases q <;> simp_all [rawShaQuery]
  · intro z _
    exact registeredComparisonList_length base I v parsed schema encode p valid S T U V check z.1

end DeviceBinding.AnonymousEnrollment.Search

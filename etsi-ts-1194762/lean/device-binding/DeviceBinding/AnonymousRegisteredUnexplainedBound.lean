-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredFailureSplit
import DeviceBinding.AnonymousRegisteredReturnedRecord
import DeviceBinding.AnonymousSearchPickedIssuance

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (schema : Schema L base.transfer.bx limbs)
variable (encode : Nonce → AnnexVerifierNonce)

local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "pg" => base.pedersen

variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
  (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "output" => registeredAccountabilityOutput base I v schema (fun n => (encode n).val) p valid S T U V (fun _ _ => check)

/-- The break alternatives of `PickedIssuance`: every disjunct except the
explanation of the retained original by the selected issuance. -/
def PickedBreak (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (accepted : RetainedAcceptance BlsG1 L limbs) (k : I.K) (z : PickedRows Row p limbs S T U V) (a : Obs)
    (ext table : ByteArray → BindingDigest) (GT HT : TomPoint) : Prop :=
  ∃ (b bbs : Obs), (z.shake.bind fun leg => leg.2.1.parsed) = some b ∧ (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs ∧
    let views := pickedViews base p a b z
    let proof := (v.scalar 0).proof bbs.output
    (∃ ops m A e, bbsExtract base.pedersen v a proof = .sig ops m A e ∧
      UnissuedCoreForgery v.core.sg (I.sk k) orig accepted m A e) ∨
    IssuerKeyExposure base.pedersen v k a proof ∨ GeneratorRelationAt base.pedersen v a proof ∨
    MatchedOpeningRelation base.pedersen v orig ext GT HT valid views proof ∨
    selectedCollision base.pedersen v (scheduledRound p) table parsed views ∨
    collideAt table (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v a)

/-- On the rows picked by the frozen output, the explanation branch of
`PickedIssuance` is the very pair the output returns. A recovery miss of
the same evidence therefore leaves only the break alternatives. -/
theorem pickedIssuance_recoveryMiss (e : E) (z : PickedRows Row p limbs S T U V) (a : Obs) (k : I.K)
    (accepted : RetainedAcceptance BlsG1 L limbs) (ext table : ByteArray → BindingDigest) (GT HT : TomPoint)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256)) check S T U V e.rows = some z)
    (ha : z.original.1.parsed = some a)
    (cases : PickedIssuance base I v parsed p (byteOriginal (fun n => (encode n).val) e.original)
      accepted k z a ext table GT HT valid)
    (miss : RecoveryMiss pg e.original ((output e).returned.map Prod.snd)) :
    PickedBreak base I v parsed schema p valid S T U V (byteOriginal (fun n => (encode n).val) e.original)
      accepted k z a ext table GT HT := by
  obtain ⟨b,bbs,hb,hbb,body⟩ := cases
  refine ⟨b,bbs,hb,hbb,?_⟩
  dsimp only at body ⊢
  rcases body with ⟨row,witness,found,explains⟩ | rest
  · exfalso
    have returned : (output e).returned = some (row,witness) := by
      have step : (output e).returned =
          selectedRecovery base I v p valid (byteOriginal (fun n => (encode n).val) e.original) z := by
        simp only [registeredAccountabilityOutput,picked]
        rfl
      rw [step,selectedRecovery_read base I v p valid _ z a b bbs ha hb hbb]
      exact found
    apply miss.2
    refine ⟨witness,by rw [returned]; rfl,accepted,row,?_⟩
    exact (byteOriginal_explains base.pedersen (fun n => (encode n).val) e.original accepted witness row).mp explains
  · exact rest

end DeviceBinding.AnonymousEnrollment.Search

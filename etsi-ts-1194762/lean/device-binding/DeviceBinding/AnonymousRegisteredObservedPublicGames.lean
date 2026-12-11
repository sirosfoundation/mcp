-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedTraceDetector
import DeviceBinding.AnonymousRegisteredUnexplainedRelationGames

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (schema : Schema L base.transfer.bx limbs) (encode : Nonce → AnnexVerifierNonce)
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- The selected hash case retains the actual parsed SHAKE and BBS siblings
from PickedBreak, so the sampled-H audit can detect it. -/
theorem pickedBreak_publicGames_observed
    (GT HT : TomPoint) (e : E) (z : PickedRows Row p limbs S T U V)
    (a : Obs) (accepted : RetainedAcceptance BlsG1 L limbs) (k : I.K)
    (outside table : ByteArray → BindingDigest)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsedRow : z.original.1.parsed = some a)
    (digest : outside (innerMessage base.pedersen v a.output) = a.inner)
    (domain : (byteOriginal (fun n => (encode n).val) e.original).issuerDomain = I.dom (I.pk k))
    (domains : ∀ row ∈ (byteOriginal (fun n => (encode n).val) e.original).issued,
      row.record.domain = (byteOriginal (fun n => (encode n).val) e.original).issuerDomain)
    (bad : PickedBreak base I v parsed schema p valid S T U V
      (byteOriginal (fun n => (encode n).val) e.original) accepted k z a outside table GT HT) :
    let orig := byteOriginal (fun n => (encode n).val) e.original
    let f := unexplainedForgeOutput base I v p S T U V z a
    let pubOut := registeredRelationOutput base I v schema p S T U V encode valid GT HT check
      (some e,(fun _ => [] : Logs honest))
    (SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) f.1 f.2.1 f.2.2 ∧
      f.1 ∉ RegisteredIssuer.successfulVectors orig.registry schema orig.issued) ∨
    unexplainedKeyOutput base I v p S T U V z a = I.sk k ∨
    IsGenRel (allGens v.core.sg base.pedersen) pubOut.1 ∨
    IsGenRel [GT,HT] pubOut.2.1 ∨
    IsGenRel (allGens v.core.sg base.pedersen) pubOut.2.2 ∨
    ReachedSelectedHashBreakAt base I v parsed schema p valid S T U V check table
      (some e,(fun _ => [] : Logs honest)) := by
  dsimp only
  have body := bad
  obtain ⟨b,bbs,hb,hbb,_⟩ := body
  have obs : PickedObservations base I schema p valid S T U V check e z a b bbs :=
    ⟨picked,parsedRow,hb,hbb⟩
  have split := pickedBreak_publicRelationGames base I v schema p S T U V parsed encode
    valid GT HT check e (fun _ => []) z a accepted k outside table
    picked parsedRow digest domain domains bad
  dsimp only at split
  rcases split with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hbGet : (z.shake.bind fun leg => leg.2.1.parsed).getD a = b := by rw [hb]; rfl
    rw [hbGet] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨e,z,a,b,bbs,rfl,obs,Or.inl h⟩))))
  · have hbbGet : (z.bbs.bind fun leg => leg.2.1.parsed).getD a = bbs := by rw [hbb]; rfl
    rw [hbbGet] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨e,z,a,b,bbs,rfl,obs,Or.inr h⟩))))

end DeviceBinding.AnonymousEnrollment.Search

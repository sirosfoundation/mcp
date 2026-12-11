-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalAcceptedSource
import DeviceBinding.AnonymousSearchRuntimeAdmission

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily
set_option quotPrecheck false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L} {template : AnnexPresentationRequest}
variable {Nonce K GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (family : ConfiguredRawFamily base template Nonce K GT)
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup family.bp2)) (point : issuer.point = base.issuer)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => family.issuerModel
local notation "VR" => verifier base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other plugins ok
local notation "PT" => parsedTail base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other plugins ok
variable (p : Profile) (env : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce)
variable (raw : DecoratedWire) (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128)
local notation "reg" => family.registration.atNonce (family.nonce n)
local notation "WV" => family.decoratedWireVerifier env positions n
local notation "WT" => family.decoratedWireParsed env positions n
local notation "old" => fixedObservation (profile := p) base.pedersen WV table sh WT raw

/-- Transport the accepted byte reader's BBS check, EPH check, and message
to the nonce-indexed ports on exactly the original wire. Only the finite
selected disclosure row is re-read under the deployment callback. -/
theorem decoratedAdmission (valid : base.transfer.Valid) (width : Nat) (pk : family.issuerModel.PK)
    (r : DecoratedBbsEphRead (reg).native positions (supplyEnvelope env raw))
    (rows : SelectedDisclosureRows r.output base.disclosures)
    (verified : family.decoratedWireChecks (profile := p) WV valid width (family.nonceBytes n) pk old [] = true) :
    let out : SelectedOutput base := ⟨family.nonceBytes n,recheckDisclosures r.output base.disclosures rows⟩
    let a := fixedObservation (profile := p) base.pedersen VR table sh PT out
    readRegisteredBbsEphOutput base (template.atNonce (family.nonce n)) (supplyEnvelope env raw).1.envelope raw.1 =
      some ⟨reg,out.2⟩ ∧ innerMessage base.pedersen VR out = innerMessage base.pedersen WV raw ∧
      localBbsOK base.pedersen VR a = true ∧ localDeviceOK base I VR p tomGT tomHT valid a = true := by
  intro out a
  let dv := family.decoratedDecodedVerifier positions n
  let get := (family.readDecoratedRaw positions n (supplyEnvelope env raw)).getD (.inl (family.fallback n))
  have getEq : get = .inr ⟨supplyEnvelope env raw,r⟩ := by
    change ((readDecoratedBbsEphOutput (reg).native positions (supplyEnvelope env raw)).map _).getD _ = _
    rw [r.accepted]
    rfl
  have registration := rechecked_registered (reg) _ r.output rows
  obtain ⟨originalEnv,originalWire,_⟩ := r.original_bytes_and_disclosures
  rw [originalEnv,originalWire] at registration
  have msg : innerMessage base.pedersen WV raw = innerMessage base.pedersen VR out := by
    change (dv.device.statement get).val = _
    rw [getEq]
    rfl
  refine ⟨registration,msg.symm,?_⟩
  have first : ((WV).device.first raw).val = ((VR).device.first out).val := by
    change (dv.device.first get).val = _
    rw [getEq]
    rfl
  have tail : BindingTail.toBytes limbs base.transfer.reps ((WT).tail raw) =
      BindingTail.toBytes limbs base.transfer.reps ((PT).tail out) := (WT).sameBytes raw |>.trans (first.trans ((PT).sameBytes out).symm)
  have ih : (old).inner = a.inner := congrArg table msg
  have root : (old).binding = a.binding := by
    change table (bindingAddress _ _) = table (bindingAddress _ _)
    rw [tail,msg]
  have words : (old).words = a.words := congrArg (fixedVerifierWords table sh p limbs base.transfer.reps) root
  have ans : wireDeviceAnswer (profile := p) valid old = observationAnswer p valid a := by
    change (projectDeviceTuple p limbs base.transfer.reps base.transfer.bc _ ((old).binding,(old).words)) = _
    rw [root,words]
    rfl
  have widthOK : out.1.size ≤ 64 := (reg).native_bounds.2.2.2.1
  let bounded : WidthChecked base := ⟨out,widthOK⟩
  have address := scalarAddress base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate
    other plugins ok bounded
  have scalarOld := family.decoratedWireObservation_scalar (profile := p) env positions n raw table sh r
  have scalar : (old).scalars 0 = a.scalars 0 := by
    rw [scalarOld]
    change _ = (let (dst,m) := registeredScalarAddress base.pedersen VR 0 out; bbsScalarView (toFieldWord (fixedExpand table m dst)))
    rw [show registeredScalarAddress base.pedersen VR 0 out = _ from address,bbsChallengeReplyAt_val]
    rfl
  unfold ConfiguredRawFamily.decoratedWireChecks at verified
  obtain ⟨bbs,eph⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp verified).2
  constructor
  · change ((VR).scalar 0).fs.accepts (((VR).scalar 0).statement out) (((VR).scalar 0).proof out) (a.scalars 0) = true
    rw [show ((VR).scalar 0).fs.accepts (((VR).scalar 0).statement out) (((VR).scalar 0).proof out) (a.scalars 0) = _ from
      scalarCheck base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other plugins ok bounded _]
    change (dv.scalar 0).fs.accepts ((dv.scalar 0).statement get) ((dv.scalar 0).proof get) ((old).scalars 0) = true at bbs
    rw [getEq,scalar] at bbs
    exact bbs
  · apply (deviceCheck base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate
      other plugins ok p valid a).2
    rw [checkConcreteEPH_iff]
    classical
    change @decide (nativeDeviceChecks p256_order_annihilates (fun _ => InnerDigestSigning.p256Representative (old).inner)
      base.pedersen tomGT tomHT (dv.codec.nativeStatement (dv.device.statement get) base.transfer.bx)
      (⟨dv.codec.nativeFirst (dv.device.statement get) (dv.device.first get),dv.device.response get⟩,
      wireDeviceAnswer (profile := p) valid old)) (Classical.propDecidable _) = true at eph
    rw [decide_eq_true_eq,getEq,ih,ans] at eph
    exact eph

end DeviceBinding.AnonymousEnrollment.Search.Runtime

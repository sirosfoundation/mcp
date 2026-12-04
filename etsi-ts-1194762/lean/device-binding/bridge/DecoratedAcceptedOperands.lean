-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedSelectedRead
import DecoratedRegisteredSources

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 1100000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

omit [DecidableEq PairingTarget] in
private theorem readDecoratedWire_out (envelope : DecoratedEnvelope) (positions : DisclosurePositions)
    (n : Nonce) (raw : DecoratedWire)
    (retained : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions
      (supplyEnvelope envelope raw)) :
    family.readDecoratedRaw positions n (supplyEnvelope envelope raw) = some (.inr ⟨_, retained⟩) := by
  unfold readDecoratedRaw
  change (readDecoratedBbsEphOutput (family.registration.atNonce (family.nonce n)).native positions
    (supplyEnvelope envelope raw)).map
    (fun out => (.inr ⟨supplyEnvelope envelope raw, out⟩ : family.DecoratedDecoded positions n)) = _
  rw [retained.accepted]
  rfl

/-- The selected observer reads CD7's actual challenge address, including
    the current output's disclosed scalars. -/
theorem decoratedWireObservation_scalar (envelope : DecoratedEnvelope) (positions : DisclosurePositions)
    (n : Nonce) (raw : DecoratedWire) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (retained : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions
      (supplyEnvelope envelope raw)) :
    (fixedObservation (profile := profile) base.pedersen (family.decoratedWireVerifier envelope positions n)
      table shake (family.decoratedWireParsed envelope positions n) raw).scalars 0 =
      (bbsChallengeReplyAt table retained.output.bbs.challengePayload).val := by
  let r := (family.registration.atNonce (family.nonce n)).native
  let v := family.decoratedDecodedVerifier positions n
  let w := family.decoratedWireVerifier envelope positions n
  let get := (family.readDecoratedRaw positions n (supplyEnvelope envelope raw)).getD (.inl (family.fallback n))
  have found : get = .inr ⟨supplyEnvelope envelope raw, retained⟩ := by
    simp only [get, family.readDecoratedWire_out envelope positions n raw retained, Option.getD_some]
  have address : registeredScalarAddress base.pedersen w 0 raw =
      (bytes bbsChallengeDst, bytes retained.output.bbs.challengePayload) := by
    change registeredScalarAddress base.pedersen v 0 get = _
    rw [found]
    let s := BbsPortStatement.ofNative L coreCount retained.output.bbs.statement
    have first := bbsPortFs_first_native r.bbsPortRequest (r.pairingData family.pairing family.bp2) s
      retained.output.bbs.proof
    change (bbsPortFirstMsg r.bbsPortRequest s retained.output.bbs.proof).native =
      Agm.Bbs.firstMsg (s.native r.bbsPortRequest) retained.output.bbs.proof at first
    change (bytes bbsChallengeDst, bbsPortPayload r.bbsPortRequest s
      (bbsPortFirstMsg r.bbsPortRequest s retained.output.bbs.proof)) = _
    unfold bbsPortPayload BbsVerifierInput.challengePayload
    have statement : s.native r.bbsPortRequest = retained.output.bbs.statement :=
      (readBbsVerifierInput_fitsPort retained.output.bbsRead).2
    rw [first, statement]
  change (let (dst, msg) := registeredScalarAddress base.pedersen w 0 raw
    bbsScalarView (toFieldWord (fixedExpand table msg dst))) = _
  rw [address, bbsChallengeReplyAt_val]

/-- Selected source checks on the actual decorated byte read give precisely
    the selected verifier's returned signing message. The scalar check uses
    the same observed public XMD word as the BBS port. -/
theorem concreteDecoratedWireRead_of_native (envelope : DecoratedEnvelope) (positions : DisclosurePositions)
    (valid : base.transfer.Valid) (width : Nat) (pk : family.issuerModel.PK) (n : Nonce)
    (raw : DecoratedWire) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (retained : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions
      (supplyEnvelope envelope raw))
    (builtEnvelope : (envelope raw).isSome = true)
    (nonce : (DeviceCanonicalCodecs.Stmt.decoded (family.decoratedWireVerifier envelope positions n).codec
      retained.output.retained.retained.2.statement).nonce = family.nonceBytes n)
    (registration : DeviceRegistrationMatches width limbs
      (family.decoratedWireVerifier envelope positions n).codec.request.params profile base.transfer)
    (issuer : let v := family.decoratedWireVerifier envelope positions n
      v.core.pk ((v.scalar 0).statement raw) = pk)
    (bbs : checkBbsVerifierInput family.pairing family.bp2
      (fun dst message => if dst = bbsChallengeDst then some (bbsChallengeReplyAt table message) else none)
      retained.output.bbs = true)
    (eph : let v := family.decoratedWireVerifier envelope positions n
      let obs := fixedObservation (profile := profile) base.pedersen v table shake
        (family.decoratedWireParsed envelope positions n) raw
      checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative obs.inner) base.pedersen
        (wireDeviceAnswer (profile := profile) valid obs) retained.output.retained.retained.2.statement
        retained.output.retained.retained.2.wire = true) :
    evalVerifierReads table shake (family.concreteDecoratedWireRead (profile := profile) envelope positions
      valid width pk n raw) = some retained.output.retained.retained.2.statement.val := by
  let r := (family.registration.atNonce (family.nonce n)).native
  let v := family.decoratedDecodedVerifier positions n
  let w := family.decoratedWireVerifier envelope positions n
  let obs := fixedObservation (profile := profile) base.pedersen w table shake
    (family.decoratedWireParsed envelope positions n) raw
  let get := (family.readDecoratedRaw positions n (supplyEnvelope envelope raw)).getD (.inl (family.fallback n))
  have read := family.readDecoratedWire_out envelope positions n raw retained
  have found : get = .inr ⟨supplyEnvelope envelope raw, retained⟩ := by
    simp only [get, read, Option.getD_some]
  have exterior : w.ok raw = true := by
    change ((envelope raw).isSome && ((family.readDecoratedRaw positions n (supplyEnvelope envelope raw)).isSome && true)) = true
    simp only [builtEnvelope, read, Option.isSome_some, Bool.and_self]
  have target : innerMessage base.pedersen w raw = retained.output.retained.retained.2.statement.val := by
    change (v.device.statement get).val = _
    rw [found]
    rfl
  have exactNonce : (DeviceCanonicalCodecs.Stmt.decoded w.codec (w.device.statement raw)).nonce =
      family.nonceBytes n := by
    change (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement get)).nonce = _
    rw [found]
    exact nonce
  let messageHash := fun _ : ByteArray => InnerDigestSigning.p256Representative obs.inner
  let answer := wireDeviceAnswer (profile := profile) valid obs
  let hash : BbsHashToScalar := fun dst message =>
    if dst = bbsChallengeDst then some (bbsChallengeReplyAt table message) else none
  have bbsChecked := (checkBbsVerifierInput_iff family.pairing family.bp2 hash retained.output.bbs).mp bbs
  have scalar : (bbsChallengeReplyAt table retained.output.bbs.challengePayload) = retained.output.bbs.proof.c := by
    have readHash := bbsChecked.2
    simp only [hash, ite_true] at readHash
    exact Option.some.inj readHash
  have replied : obs.scalars 0 = retained.output.bbs.proof.c.val :=
    (family.decoratedWireObservation_scalar envelope positions n raw table shake retained).trans
      (congrArg ZMod.val scalar)
  have selectedBbs : nativeCheckAt (profile := profile) w.codec w.scalar w.device p256_order_annihilates
      messageHash base.pedersen tomGT tomHT 0 obs.output (.inl (obs.scalars 0)) = true := by
    change (v.scalar 0).fs.accepts ((v.scalar 0).statement get) ((v.scalar 0).proof get) (obs.scalars 0) = true
    rw [found]
    change (bbsPortFs r.bbsPortRequest (r.pairingData family.pairing family.bp2)).accepts
      (BbsPortStatement.ofNative L coreCount retained.output.bbs.statement) retained.output.bbs.proof
      (obs.scalars 0) = true
    have fitted : (BbsPortStatement.ofNative L coreCount retained.output.bbs.statement).native r.bbsPortRequest =
        retained.output.bbs.statement := (readBbsVerifierInput_fitsPort retained.output.bbsRead).2
    rw [replied, bbsPortFs_accepts, fitted]
    change ((Agm.Bbs.fs ⟨family.pairing, family.bp2, r.issuer⟩).checks
      retained.output.bbs.statement retained.output.bbs.proof &&
      decide (retained.output.bbs.proof.c = retained.output.bbs.proof.c)) = true
    have issuerPoint : retained.output.bbs.issuer = r.issuer := retained.output.issuer
    rw [← issuerPoint]
    simp only [bbsChecked.1, decide_true, Bool.and_self]
  have selectedEph : nativeCheckAt (profile := profile) w.codec w.scalar w.device p256_order_annihilates
      messageHash base.pedersen tomGT tomHT (Fin.last 3) obs.output (.inr answer) = true := by
    classical
    change @decide (nativeDeviceChecks p256_order_annihilates messageHash base.pedersen tomGT tomHT
      (v.codec.nativeStatement (v.device.statement get) base.transfer.bx)
      (⟨v.codec.nativeFirst (v.device.statement get) (v.device.first get), v.device.response get⟩, answer))
      (Classical.propDecidable _) = true
    rw [decide_eq_true_eq, found]
    exact (checkConcreteEPH_iff messageHash base.pedersen answer
      retained.output.retained.retained.2.statement retained.output.retained.retained.2.wire).mp eph
  have checks : family.decoratedWireChecks (profile := profile) w valid width (family.nonceBytes n) pk obs [] = true := by
    simp only [decoratedWireChecks, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨exterior, ⟨exactNonce, registration, by simp [Signing.MessageFresh], issuer⟩⟩, ⟨selectedBbs, selectedEph⟩⟩
  rw [family.concreteDecoratedWireRead_eval]
  change (if family.decoratedWireChecks (profile := profile) w valid width (family.nonceBytes n) pk obs [] then
    some (innerMessage base.pedersen w raw) else none) = _
  simp only [checks, ite_true, target]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.decoratedWireObservation_scalar

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.concreteDecoratedWireRead_of_native

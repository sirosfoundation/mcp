-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import MatchedSelectedAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

local notation "RawTrace" => InnerDigestNative.Observation BbsEphRawPresentation limbs base.transfer.reps × SigningLog

/-- Values at the selected source's BBS and EPH equation boundary. They
    can be obtained by a public-read program before testing its equations. -/
structure RetainedSourceInputs (Bls Tom SourceG2 SourceGT PairingTarget : Type)
    [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] (limbs reps : Nat) where
  bls : CD7RecomputeInterpretation Bls
  tom : TomLinkInterpretation Tom
  link : SocketLinkInputs Tom
  curve : SocketOnCurveInputs Tom
  transfer : SocketTransferInputs Bls Tom limbs reps
  sm : SocketSMInputs Tom
  scale : (Nat × Nat) → Nat → Option (Nat × Nat)
  pairing : BlsPairingInterpretation Bls SourceG2 SourceGT PairingTarget
  bbs : CD7ChallengeInputs Bls
  issuer : SourceG2
  encode : Bls → Octets
  sourceHash : Octets → Octets → Nat

/-- The selected source computation's guards, four EPH equations, BBS
    pairing product and BBS challenge equality. -/
structure RetainedSourceInputs.Checks {Bls Tom SourceG2 SourceGT GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT] {limbs reps : Nat}
    (input : RetainedSourceInputs Bls Tom SourceG2 SourceGT GT limbs reps) (width : Nat) : Prop where
  publicGuards : SocketDevicePublicGuards input.transfer.cfg limbs input.link.representative input.link.nonceX
  linkCheck : input.tom.sourceChecks (input.tom.linkStatement width input.link.tomCommitments input.link.hPoint input.link.linkedPoint)
    input.link.announcement input.link.challenge input.link.response
  curveCheck : input.tom.sourceOnCurveChecks (input.tom.foldCommitments width input.curve.tomCommitments)
    input.curve.first input.curve.challenge input.curve.response
  transferChecks : ∀ j i, input.bls.toBlsTransferInterpretation.sourceChecks input.tom input.transfer.cfg input.transfer.y0 input.transfer.y1
    (input.transfer.statement j i) (input.transfer.response (finProdFinEquiv (j, i)))
  smChecks : ∀ i, input.tom.sourceSMChecks (input.scale input.sm.noncePoint (input.sm.response i).alpha)
    input.sm.linkedPoint (input.sm.first i) (input.sm.bit i) (input.sm.challenge i) (input.sm.response i)
  pairCheck : input.pairing.sourceCheck input.bbs.recompute.Abar input.bbs.recompute.Bbar input.issuer
  challengeCheck : input.sourceHash (input.bls.challengePreimage input.encode input.bbs) bbsChallengeDst = input.bbs.recompute.c

/-- Byte, setup, primitive and reply agreements on the original raw input.
    The BBS shape concerns the structure of the parsed inputs. -/
structure SourceSelectedPairAlignment (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : BbsEphRawPresentation) (log : SigningLog)
    (Bls Tom SourceG2 SourceGT : Type)
    extends RetainedSourceInputs Bls Tom SourceG2 SourceGT PairingTarget limbs base.transfer.reps where
  wire : CanonicalSelectedBbsReadback (family.registration.atNonce (family.nonce n)).native raw.envelope raw.presentation
  frame : CanonicalSelectedEphFrame wire
  linkAgreement :
    let obs := fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw
    RegisteredLinkAgreement frame tom link (fun _ => InnerDigestSigning.p256Representative obs.inner)
      (selectedDeviceReply (profile := profile) valid (obs, log))
  curveAgreement :
    let obs := fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw
    RegisteredOnCurveAgreement frame tom curve (selectedDeviceReply (profile := profile) valid (obs, log))
  transferAgreement :
    let obs := fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw
    RegisteredTransferAgreement frame bls.toBlsTransferInterpretation tom transfer
      (selectedDeviceReply (profile := profile) valid (obs, log))
  smAgreement :
    let obs := fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw
    RegisteredSMAgreement frame tom sm scale (selectedDeviceReply (profile := profile) valid (obs, log))
  pairingEq : pairing.pair = family.pairing
  bp2Eq : pairing.g2 pairing.sourceBP2 = family.bp2
  encodeEq : ∀ point, encode point = serializeG1 (bls.point point)
  observedChallenge :
    bbsChallengeReplyAt table (bls.challengePreimage encode bbs) =
      (sourceHash (bls.challengePreimage encode bbs) bbsChallengeDst : BLSScalar)
  bbsMatch : ∀ out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native,
    family.readRaw n raw = some out →
    out.bbs.SourceShape ∧
    pairing.g1 bbs.recompute.Abar = out.bbs.statement.Abar ∧
    pairing.g1 bbs.recompute.Bbar = out.bbs.statement.Bbar ∧
    pairing.g2 issuer = out.bbs.issuer ∧
    bls.ChallengeAgreement bbs out.bbs
  domain : BLSScalar
  generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
    (fun point => point != 0 && point != base.generators.P1)) = true ∧
    (base.generators.Q1 :: List.ofFn base.generators.H).Nodup
  configuredDomain : base.hashToScalar bbsDomainDst
    (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) = some domain
  configuration : ∀ out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native,
    family.readRaw n raw = some out →
    let v := family.decoded n
    (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement out)).nonce = family.nonceBytes n ∧
    DeviceRegistrationMatches width limbs v.codec.request.params profile base.transfer ∧
    v.core.pk ((v.scalar 0).statement out) = family.issuerModel.pk k

/-- The same original byte and primitive agreements with the checked local equations. -/
structure SourceSelectedPairMatch (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : BbsEphRawPresentation) (log : SigningLog)
    (Bls Tom SourceG2 SourceGT : Type)
    extends family.SourceSelectedPairAlignment (profile := profile) valid k width n table sh raw log
      Bls Tom SourceG2 SourceGT where
  checked : toSourceSelectedPairAlignment.toRetainedSourceInputs.Checks base.transfer.bx

/-- Freshness enters at the retained device signing message. -/
theorem SourceSelectedPairMatch.guard_of_fresh
    {valid : base.transfer.Valid} {k : K} {width : Nat} {n : Nonce}
    {table : ByteArray → BindingDigest} {sh : ByteArray → Prefix128} {raw : BbsEphRawPresentation} {log : SigningLog}
    {Bls Tom SourceG2 SourceGT : Type}
    (source : family.SourceSelectedPairMatch (profile := profile) valid k width n table sh raw log
      Bls Tom SourceG2 SourceGT)
    (out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native)
    (read : family.readRaw n raw = some out)
    (fresh : Signing.MessageFresh log (innerMessage base.pedersen (family.decoded n) out)) :
    family.selectedPhysicalGuard (profile := profile) k width n log out := by
  obtain ⟨nonce, registration, issuer⟩ := source.configuration out read
  exact ⟨nonce, registration, fresh, issuer⟩

omit [DecidableEq PairingTarget] in
private theorem readRaw_of_registeredRead {n : Nonce} {raw : BbsEphRawPresentation}
    {out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native}
    (read : readRegisteredBbsEphOutput base (template.atNonce (family.nonce n)) raw.envelope raw.presentation =
      some ⟨family.registration.atNonce (family.nonce n), out⟩) :
    family.readRaw n raw = some out := by
  rw [nonceFamily_readRaw_registered family.registration (family.nonce n) raw] at read
  cases hRead : family.readRaw n raw with
  | none =>
    change nonceFamily_readRaw family.registration (family.nonce n) raw = none at hRead
    simp [hRead] at read
  | some decoded =>
    change nonceFamily_readRaw family.registration (family.nonce n) raw = some decoded at hRead
    simp only [hRead, Option.map_some, Option.some.injEq, Sigma.mk.inj_iff] at read
    exact congrArg some (eq_of_heq read.2)

/-- The source link message is read from the same registered device
    statement. This equality uses only the byte and primitive alignment. -/
theorem linkMessage_of_source_alignment
    {valid : base.transfer.Valid} {k : K} {width : Nat} {n : Nonce}
    {table : ByteArray → BindingDigest} {sh : ByteArray → Prefix128} {raw : BbsEphRawPresentation}
    {log : SigningLog} {Bls Tom SourceG2 SourceGT : Type}
    (alignment : family.SourceSelectedPairAlignment (profile := profile) valid k width n table sh raw log
      Bls Tom SourceG2 SourceGT)
    (out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native)
    (read : family.readRaw n raw = some out) :
    alignment.link.message = innerMessage base.pedersen (family.decoded n) out := by
  obtain ⟨decoded, registered, _, _, _, _, _, _, _, _, _, _, _, _, message, _, _, _, _⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames (family.registration.atNonce (family.nonce n))
      alignment.wire alignment.frame alignment.domain alignment.generators alignment.configuredDomain
  have same := Option.some.inj ((family.readRaw_of_registeredRead registered).symm.trans read)
  subst out
  exact alignment.linkAgreement.message.trans message.symm

private theorem observedScalar_of_source
    (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : BbsEphRawPresentation) (log : SigningLog)
    {Bls Tom SourceG2 SourceGT : Type}
    (source : family.SourceSelectedPairMatch (profile := profile) valid k width n table sh raw log
      Bls Tom SourceG2 SourceGT)
    (out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native)
    (rawRead : family.readRaw n raw = some out) :
    (fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh
      (family.parsed n) raw).scalars 0 = out.bbs.proof.c.val := by
  have agreement := (source.bbsMatch out rawRead).2.2.2.2
  have scalar := family.fixedObservation_selected_scalar (profile := profile) n table sh raw out rawRead
  rw [← source.bls.challengePreimage_eq source.encode source.encodeEq source.bbs out.bbs agreement,
    source.observedChallenge, source.checked.challengeCheck, agreement.arithmetic.c] at scalar
  exact scalar

/-- The selected byte verifier reuses the supplied source equations and
    interpretations at the exact registered input and public observation. -/
theorem selectedPhysicalPremises_of_source
    (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : BbsEphRawPresentation) (log : SigningLog)
    {Bls Tom SourceG2 SourceGT : Type}
    (source : family.SourceSelectedPairMatch (profile := profile) valid k width n table sh raw log
      Bls Tom SourceG2 SourceGT)
    (callback : base.hashToScalar bbsChallengeDst (source.bls.challengePreimage source.encode source.bbs) =
      some (source.sourceHash (source.bls.challengePreimage source.encode source.bbs) bbsChallengeDst : BLSScalar))
    (fresh : ∀ out, family.readRaw n raw = some out →
      Signing.MessageFresh log (innerMessage base.pedersen (family.decoded n) out)) :
    let obs := fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw
    family.SelectedPhysicalPremises (profile := profile) valid k width n (obs, log) := by
  intro obs
  let registration := family.registration.atNonce (family.nonce n)
  obtain ⟨out, read, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eph, bbs⟩ :=
    readRegisteredBbsEphOutput_acceptsSelectedPair_of_source registration source.wire source.frame
      source.bls source.tom source.link source.curve source.transfer source.sm source.scale
      (fun _ => InnerDigestSigning.p256Representative obs.inner)
      (selectedDeviceReply (profile := profile) valid (obs, log))
      source.linkAgreement source.curveAgreement source.transferAgreement source.smAgreement source.checked.publicGuards
      source.checked.linkCheck source.checked.curveCheck source.checked.transferChecks source.checked.smChecks
      source.pairing source.bbs source.issuer family.bp2 source.bp2Eq source.checked.pairCheck
      source.encode source.encodeEq source.sourceHash bbsChallengeDst rfl callback source.checked.challengeCheck
      (fun out h => source.bbsMatch out (family.readRaw_of_registeredRead h)) source.domain source.generators source.configuredDomain
  have rawRead := family.readRaw_of_registeredRead read
  have scalar := family.observedScalar_of_source (profile := profile) valid k width n table sh raw log source out rawRead
  exact ⟨out, rawRead, source.guard_of_fresh family out rawRead (fresh out rawRead), source.pairingEq ▸ bbs, scalar, eph⟩

/-- Verify a matched source pair in the sampled world. Provisioning supplies
    the configured domain. The BBS proof hash uses the observed XMD reply. -/
theorem selectedPhysicalScore_of_observed_source
    (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : BbsEphRawPresentation) (log : SigningLog)
    {Bls Tom SourceG2 SourceGT : Type}
    (source : family.SourceSelectedPairMatch (profile := profile) valid k width n table sh raw log
      Bls Tom SourceG2 SourceGT)
    (fresh : ∀ out, family.readRaw n raw = some out →
      Signing.MessageFresh log (innerMessage base.pedersen (family.decoded n) out)) :
    let obs := fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw
    family.selectedPhysicalScore (profile := profile) valid k width n (obs, log) = true := by
  intro obs
  let registration := family.registration.atNonce (family.nonce n)
  obtain ⟨out, read, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eph⟩ :=
    readRegisteredBbsEphOutput_acceptsEPH_of_source registration source.wire source.frame
      source.bls.toBlsTransferInterpretation source.tom source.link source.curve source.transfer source.sm source.scale
      (fun _ => InnerDigestSigning.p256Representative obs.inner)
      (selectedDeviceReply (profile := profile) valid (obs, log))
      source.linkAgreement source.curveAgreement source.transferAgreement source.smAgreement source.checked.publicGuards
      source.checked.linkCheck source.checked.curveCheck source.checked.transferChecks source.checked.smChecks
      source.domain source.generators source.configuredDomain
  have rawRead := family.readRaw_of_registeredRead read
  obtain ⟨shape, abar, bbar, issuer, agreement⟩ := source.bbsMatch out rawRead
  let observedHash : BbsHashToScalar := fun dst payload =>
    if dst = bbsChallengeDst then some (bbsChallengeReplyAt table payload) else none
  have hashAgreement : observedHash bbsChallengeDst (source.bls.challengePreimage source.encode source.bbs) =
      some (source.sourceHash (source.bls.challengePreimage source.encode source.bbs) bbsChallengeDst : BLSScalar) := by
    simpa [observedHash] using congrArg some source.observedChallenge
  have bbs := out.bbs.check_of_source shape source.pairing source.bbs.recompute.Abar source.bbs.recompute.Bbar
    source.issuer family.bp2 abar bbar issuer source.bp2Eq source.checked.pairCheck source.bls source.bbs source.encode
    source.encodeEq agreement source.sourceHash observedHash bbsChallengeDst rfl hashAgreement source.checked.challengeCheck
  have scalar := family.observedScalar_of_source (profile := profile) valid k width n table sh raw log source out rawRead
  exact family.selectedPhysicalScore_of_observed_checks (profile := profile) valid k width n (obs, log) out rawRead
    (source.guard_of_fresh family out rawRead (fresh out rawRead)) observedHash (source.pairingEq ▸ bbs) scalar eph

open ShakeFork.Counting AuxiliaryXmd AuxiliaryTrials ENNReal

/-- Specialize the matched source bound to the selected-pair transfer,
    with the original physical pass and public replies. -/
theorem source_selected_lazy_bound
    {State Bls Tom SourceG2 SourceGT : Type} [SampleableType Nonce]
    (payload : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment base.transfer.bx (secret • p256Generator))
    (pre : family.issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client BbsEphRawPresentation) (fallbackMessage : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat)
    (source : K → Nonce → RawTrace → Bool)
    (matched : ∀ k n table sh raw log,
      let obs := fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh
        (family.parsed n) raw
      source k n (obs, log) = true →
      ∃ correspondence : family.SourceSelectedPairMatch (profile := profile) valid k base.layout.deviceAttribute.bits
          n table sh raw log Bls Tom SourceG2 SourceGT,
        base.hashToScalar bbsChallengeDst (correspondence.bls.challengePreimage correspondence.encode correspondence.bbs) =
          some (correspondence.sourceHash (correspondence.bls.challengePreimage correspondence.encode correspondence.bbs)
            bbsChallengeDst : BLSScalar) ∧
        ∀ out, family.readRaw n raw = some out →
          Signing.MessageFresh log (innerMessage base.pedersen (family.decoded n) out)) :
    let signedIndex := base.layout.layout.limbsSignedIndex
    let width := base.layout.deviceAttribute.bits
    let padded := family.paddedVerifier payload false
    let paddedTail := family.paddedParsed payload false
    let P : State → Nonce → P256Point → OracleComp Client (BbsEphRawPresentation × (Fin 2 → Nat)) := fun st n Q => padWallet payload (wallet st n Q)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let Q := secret • p256Generator
    let Z := IssuedSearchState (↥keys → BindingDigest) K State Nonce L
    let setup : ProbComp Z := publicIssuedState (I := family.issuerModel) keys Q signedIndex enrollment.issuedLimbs pre
    let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) base.pedersen padded paddedTail
      (bbsOutsideBytes z.1) secret outsideShake P [] z.2.2.1.1 z.2.2.2
    let coeffs := fun (z : Z) => bbsRelationVectorsAt (profile := profile) base.pedersen padded family.nonceBytes tomGT tomHT valid
      width (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2
    let strong := fun (z : Z) => registeredStrongDraw (profile := profile) base.pedersen (padded z.2.2.2) tomGT tomHT valid
      z.2.1 width (family.nonceBytes z.2.2.2) (bbsOutsideBytes z.1) outsideShake (paddedTail z.2.2.2)
      (P z.2.2.1.1 z.2.2.2) secret fallbackMessage
    let ext := $ᵗ (↥keys → BindingDigest)
    let game := fun x => registeredEnrollmentGames (profile := profile) base.pedersen padded paddedTail family.nonceBytes tomGT tomHT valid
      width (bbsOutsideBytes x) secret outsideShake enrollment signedIndex pre P [] T U V base.generators
    let actual := enrolledScoreProgram (profile := profile) base.pedersen family.verifier family.parsed source
      secret outsideShake signedIndex enrollment.issuedLimbs pre wallet []
    let p := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let loss := scarcityAllowance limbs base.transfer.reps base.transfer.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs base.transfer.reps (Fintype.card (PARoles profile)) ht hx T U
    let localLoss :=
      (adv (setup >>= strong) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (relExp [tomGT,tomHT] (setup >>= fun z => (fun r => (coeffs z r).1) <$> run z)) +
       adv (relExp [base.pedersen.Y0,base.pedersen.Y1] (setup >>= fun z => (fun r => (coeffs z r).2) <$> run z))) +
      (deviceTrialLoss limbs T U (Fintype.card (PARoles profile)) (cost+cost) +
       V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)))
    p^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((min 1 localLoss).toReal + (adv (ext >>= fun x => (game x).forge)).toReal +
       (adv (ext >>= fun x => (game x).key)).toReal + (adv (ext >>= fun x => (game x).relation)).toReal +
       ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) + p / (2^128 : Nat)) := by
  apply family.matched_source_lazy_bound (profile := profile) payload valid bitsMatch paramsMatch secret nonzero
    outsideShake enrollment pre wallet fallbackMessage qH qG s signBudget shaBudget shakeBudget ht hx T U hb V source
  intro k n table sh raw log obs accepted
  obtain ⟨correspondence, callback, fresh⟩ := matched k n table sh raw log accepted
  exact family.selectedPhysicalPremises_of_source (profile := profile) valid k base.layout.deviceAttribute.bits
    n table sh raw log correspondence callback fresh

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.selectedPhysicalPremises_of_source
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.source_selected_lazy_bound
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.selectedPhysicalScore_of_observed_source

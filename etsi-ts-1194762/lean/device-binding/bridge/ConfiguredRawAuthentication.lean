-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ConfiguredBbsIssuer
import DeviceBinding.RawOutputReaderDomain
import DeviceBinding.EnrolledPublicAuthentication
import DeviceBinding.RegisteredRecoveryGames

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Rewinding Socket CanonicalFourSlot
  AuxiliaryXmd AuxiliaryTrials AcceptedTranscript
open ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Fixed registered setup for one family of independently sampled nonces.
    One genuine retained presentation witnesses the reader domain.
    Issuance supplies its existing key law and signing callback. -/
structure ConfiguredRawFamily {limbs coreCount L : Nat}
    (base : BbsEphRequest limbs coreCount L) (template : AnnexPresentationRequest)
    (Nonce K PairingTarget : Type) [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] where
  registration : AnnexRequestRegistration base template
  nonce : Nonce → AnnexVerifierNonce
  seed : (n : AnnexVerifierNonce) × BbsEphOutput (registration.atNonce n).native
  bp2 : BlsG2
  pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] PairingTarget
  nondegenerate : ∀ point, pairing point bp2 = 0 → point = 0
  keyGen : ProbComp K
  key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2)
  sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar)
  otherScalar : (n : Nonce) → Fin 2 → ScalarVerifierPort (BbsEphOutput (registration.atNonce (nonce n)).native)
  otherPlugins : (n : Nonce) → (i : Fin 2) → ScalarPluginPort (otherScalar n i) base.pedersen
  outsideChecks : (n : Nonce) → BbsEphOutput (registration.atNonce (nonce n)).native → Bool

namespace ConfiguredRawFamily

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

abbrev issuerModel : Issuer BLSScalar BlsG1 L :=
  (base.issuerSetup family.bp2).issuerModel family.keyGen family.key family.sign

def nonceBytes (n : Nonce) : ByteArray := (family.nonce n).val

def readRaw (n : Nonce) : BbsEphRawPresentation → Option (BbsEphOutput (family.registration.atNonce (family.nonce n)).native) :=
  nonceFamily_readRaw family.registration (family.nonce n)

noncomputable def fallback (n : Nonce) : BbsEphOutput (family.registration.atNonce (family.nonce n)).native :=
  nonceFamily_fallbackOfRead family.registration ⟨family.seed.1, ⟨family.seed.2⟩⟩ (family.nonce n)

noncomputable def decoded (n : Nonce) :
    PreNonceVerifier BlsG1 TomPoint (BbsEphOutput (family.registration.atNonce (family.nonce n)).native)
      limbs coreCount L base.transfer family.issuerModel base.pedersen :=
  (family.fallback n).configuredNativeVerifier family.pairing family.bp2 family.keyGen family.key family.sign
    family.nondegenerate (family.otherScalar n) (family.otherPlugins n) (family.outsideChecks n)

noncomputable def verifier (n : Nonce) :
    PreNonceVerifier BlsG1 TomPoint BbsEphRawPresentation limbs coreCount L base.transfer family.issuerModel base.pedersen :=
  (family.decoded n).onRawOrReject (family.readRaw n) (family.fallback n)

private noncomputable def decodedTail (n : Nonce) : ParsedBindingTail base.pedersen (family.decoded n) :=
  let real := family.fallback n
  let issuer := real.configuredPublicKey family.bp2
  let honest := (real.configuredIssuerModel_agrees family.bp2 family.keyGen family.key family.sign).1
  bbsEphPreNonceVerifier_parsedTail (I := family.issuerModel) (family.registration.atNonce (family.nonce n)).native
    family.pairing family.bp2 (family.otherScalar n) issuer honest family.nondegenerate
    (family.otherPlugins n) (family.outsideChecks n)

noncomputable def parsed (n : Nonce) : ParsedBindingTail base.pedersen (family.verifier n) :=
  (family.decodedTail n).onRawOrReject (family.readRaw n) (family.fallback n)

theorem generators (n : Nonce) : (family.verifier n).core.sg = base.generators := rfl

theorem domOK (n : Nonce) (raw : BbsEphRawPresentation) :
    let v := family.verifier n
    v.core.domain ((v.scalar 0).statement raw) = family.issuerModel.dom (v.core.pk ((v.scalar 0).statement raw)) :=
  (family.fallback n).configuredNativeVerifier_domOK family.pairing family.bp2 family.keyGen family.key family.sign
    family.nondegenerate (family.otherScalar n) (family.otherPlugins n) (family.outsideChecks n)
    ((family.readRaw n raw).getD (family.fallback n))

theorem coreDecoded (n : Nonce) (raw : BbsEphRawPresentation) :
    let v := family.verifier n
    v.core.commitments ((v.scalar 0).statement raw) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement raw)).coreCommitments := by
  let real := family.fallback n
  let issuer := real.configuredPublicKey family.bp2
  let honest := (real.configuredIssuerModel_agrees family.bp2 family.keyGen family.key family.sign).1
  exact bbsEphPreNonceVerifier_coreDecoded (I := family.issuerModel) (family.registration.atNonce (family.nonce n)).native
    family.pairing family.bp2 (family.otherScalar n) issuer honest family.nondegenerate (family.otherPlugins n)
    (family.outsideChecks n) ((family.readRaw n raw).getD (family.fallback n))

theorem positions (k : K) (n : Nonce) (raw : BbsEphRawPresentation) :
    let v := family.verifier n
    v.ok raw = true → v.core.pk ((v.scalar 0).statement raw) = family.issuerModel.pk k →
    ∃ len : (v.core.committedIndexes ((v.scalar 0).statement raw)).length = coreCount,
      ∀ j, (v.core.committedIndexes ((v.scalar 0).statement raw))[(v.codec.request.corePosition j).val]'
        (by simpa only [len] using (v.codec.request.corePosition j).isLt) = base.layout.layout.limbsSignedIndex j := by
  let real := family.fallback n
  let issuer := real.configuredPublicKey family.bp2
  let agrees := real.configuredIssuerModel_agrees family.bp2 family.keyGen family.key family.sign
  exact (rawBoundReaderPremises (I := family.issuerModel) family.registration (family.nonce n) family.pairing family.bp2 issuer agrees.1
    family.nondegenerate (family.otherScalar n) (family.otherPlugins n) (family.outsideChecks n) real k agrees.2).2.2.2 raw

local notation "RawTrace" => InnerDigestNative.Observation BbsEphRawPresentation limbs base.transfer.reps × SigningLog

/-- Score only the actual retained raw presentation. On a read failure the
    original branch rejects. On success the replies and physical log are
    taken directly from the original pass. -/
noncomputable def rawScore (valid : base.transfer.Valid) (k : K) (schemaWidth : Nat) (n : Nonce)
    (trace : RawTrace) : Bool :=
  match family.readRaw n trace.1.output with
  | none => false
  | some out =>
    registeredScore (profile := profile) base.pedersen (family.decoded n) tomGT tomHT valid k schemaWidth
      (family.nonceBytes n) (trace.1.onRead (fun _ => out), trace.2)

theorem score_eq (valid : base.transfer.Valid) (k : K) (schemaWidth : Nat) (n : Nonce) (trace : RawTrace) :
    registeredScore (profile := profile) base.pedersen (family.verifier n) tomGT tomHT valid k schemaWidth
      (family.nonceBytes n) trace = family.rawScore (profile := profile) valid k schemaWidth n trace := by
  unfold verifier registeredScore
  refine (innerScore_onRawOrReject (profile := profile) (family.decoded n) (family.readRaw n) (family.fallback n)
    tomGT tomHT valid k schemaWidth (family.nonceBytes n) ((trace.1, (fun _ => none, fun _ => none)), (0, trace.2))).trans ?_
  unfold rawScore readOrRejectScore
  cases family.readRaw n trace.1.output <;> rfl

theorem framed (valid : base.transfer.Valid) (k : K) (schemaWidth : Nat) (n : Nonce) (trace : RawTrace)
    (full : registeredScore (profile := profile) base.pedersen (family.verifier n) tomGT tomHT valid k schemaWidth
      (family.nonceBytes n) trace = true) :
    ∃ s m hn, innerMessage base.pedersen (family.verifier n) trace.1.output = deviceMessageAddress s m hn ∧
      16 ≤ m.size ∧ 32 ≤ hn.size := by
  let real := family.fallback n
  let issuer := real.configuredPublicKey family.bp2
  let honest := (real.configuredIssuerModel_agrees family.bp2 family.keyGen family.key family.sign).1
  obtain ⟨_, _, _, _, _, s, hn, address, nonceWidth, holderWidth⟩ :=
    rawBoundScore_readback (profile := profile) (I := family.issuerModel) family.registration (family.nonce n) family.pairing family.bp2
      issuer honest family.nondegenerate (family.otherScalar n) (family.otherPlugins n) (family.outsideChecks n)
      real valid k schemaWidth trace.1 trace.2 full
  exact ⟨s, family.nonceBytes n, hn, address, nonceWidth, holderWidth⟩

/-- On the supported original physical pass, the retained signing log is
    exactly the physical signer log used by the raw score. -/
theorem physical_original_score (valid : base.transfer.Valid) (k : K) (schemaWidth : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (secret : P256Scalar)
    (wallet : OracleComp Client BbsEphRawPresentation)
    (pass : (RawTrace × ReplayMemo) × SigningLog)
    (supported : pass ∈ support ((simulateQ (Signing.signingImpl p256XModOrder p256Generator
      (InnerDigestSigning.p256Representative ∘ table) secret)
      (fixedClient table shake (tapePass (observePublicPass (profile := profile) base.pedersen
        (family.verifier n) (family.parsed n) wallet) (fixedTape.empty, fun _ => none)))).run [])) :
    family.rawScore (profile := profile) valid k schemaWidth n (pass.1.1.1, pass.2) =
      registeredScore (profile := profile) base.pedersen (family.verifier n) tomGT tomHT valid k schemaWidth
        (family.nonceBytes n) pass.1.1 := by
  have log := original_tape_log_exact table shake secret
    (observePublicPass (profile := profile) base.pedersen (family.verifier n) (family.parsed n) wallet) pass supported
  rw [← log]
  exact (family.score_eq (profile := profile) valid k schemaWidth n pass.1.1).symm

/-- Apply the exact registered strong-signature and relation games to the
    same configured verifier that scores the original raw presentation. -/
theorem kept_recovery_bound
    (valid : base.transfer.Valid) (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (nonzero : secret ≠ 0)
    (outsideShake : ByteArray → Prefix128) (k : K) (n : Nonce)
    (wallet : P256Point → OracleComp Client BbsEphRawPresentation)
    (fallbackMessage : ByteArray) (s T U V : Nat)
    (budget : IsQueryBoundP (wallet (secret • p256Generator)) (fun t => physicalSignCost t = true) s) :
    let Q := secret • p256Generator
    let v := family.verifier n
    let width := base.layout.deviceAttribute.bits
    let run := bbsSearch (profile := profile) base.pedersen v outside secret outsideShake (family.parsed n)
      (wallet Q) [] T U V
    let coeffs := bbsRelationVectorsAt (profile := profile) base.pedersen family.verifier family.nonceBytes
      tomGT tomHT valid width outside secret k n
    Pr{let r ← run}[bbsKeptAt (profile := profile) base.pedersen family.verifier family.nonceBytes
      tomGT tomHT valid width outside k n r ∧ bbsRecoveryAt (profile := profile) base.pedersen
      family.verifier family.nonceBytes tomGT tomHT valid width outside secret k n r] ≤
      (adv (registeredStrongDraw (profile := profile) base.pedersen v tomGT tomHT valid k width (family.nonceBytes n)
        outside outsideShake (family.parsed n) wallet secret fallbackMessage) +
        s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (relExp [tomGT,tomHT] ((fun r => (coeffs r).1) <$> run)) +
       adv (relExp [base.pedersen.Y0,base.pedersen.Y1] ((fun r => (coeffs r).2) <$> run))) :=
  kept_recovery_le_games (profile := profile) base.pedersen family.verifier family.parsed family.nonceBytes
    (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
    tomGT tomHT valid base.layout.deviceAttribute.bits outside secret nonzero outsideShake k n wallet
    fallbackMessage s T U V budget (family.framed (profile := profile) valid k base.layout.deviceAttribute.bits n)

section Enrolled

variable {State : Type} [SampleableType Nonce]

/-- Score the actual original physical registration program with the raw
    reader and the original physical pass replies. -/
noncomputable def physicalRegistrationEvent (k : K) (valid : base.transfer.Valid)
    (width : base.transfer.bx = 64 ∨ base.transfer.bx = 96 ∨ base.transfer.bx = 128)
    (pre : family.issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → SharedDeviceProver limbs base.transfer.reps BbsEphRawPresentation)
    (shake : ByteArray → Prefix128) : OracleComp Raw Bool :=
  (fun result => family.rawScore (profile := profile) valid k base.layout.deviceAttribute.bits result.1
    result.2.2) <$>
    registeredOriginal (profile := profile) base.pedersen family.verifier family.parsed k width
      base.layout.layout.limbsSignedIndex pre wallet shake

theorem physicalRegistrationEvent_eq (k : K) (valid : base.transfer.Valid)
    (width : base.transfer.bx = 64 ∨ base.transfer.bx = 96 ∨ base.transfer.bx = 128)
    (pre : family.issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → SharedDeviceProver limbs base.transfer.reps BbsEphRawPresentation)
    (shake : ByteArray → Prefix128) :
    family.physicalRegistrationEvent (profile := profile) k valid width pre wallet shake =
    (fun result => registeredScore (profile := profile) base.pedersen (family.verifier result.1)
      tomGT tomHT valid k base.layout.deviceAttribute.bits (family.nonceBytes result.1) result.2.2) <$>
    registeredOriginal (profile := profile) base.pedersen family.verifier family.parsed k width
      base.layout.layout.limbsSignedIndex pre wallet shake := by
  unfold physicalRegistrationEvent
  simp only [family.score_eq (profile := profile)]

/-- The full original enrolled acceptance program, with rejection decided
    by the actual registered reader. The physical experiment and public
    oracle draws are the ones used by the pinned enrolled games. -/
noncomputable def rawEnrollmentAccept (valid : base.transfer.Valid)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment base.transfer.bx (secret • p256Generator))
    (pre : family.issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client BbsEphRawPresentation)
    (log : SigningLog) : ProbComp Bool :=
  let Q := secret • p256Generator
  let keyed : ProbComp (K × ((State × List (Fin L → BLSScalar)) × Nonce)) := do
    let k ← family.issuerModel.keyGen
    let z ← preNonceDraw family.issuerModel k Q base.layout.layout.limbsSignedIndex enrollment.issuedLimbs pre
      (Nonce := Nonce)
    pure (k, z)
  let draw : ProbComp (World limbs base.transfer.reps × SeedTable) := do
    let s ← $ᵗ SeedTable
    let w ← $ᵗ World limbs base.transfer.reps
    pure (w, s)
  keyed >>= fun kz =>
    (fun c => firstGood (fun _ => family.rawScore (profile := profile) valid kz.1
      base.layout.deviceAttribute.bits kz.2.2) c) <$>
    (draw >>= fun ws => observedExperiment (profile := profile) base.pedersen (family.verifier kz.2.2) secret
      (sha (bbsOutside outside ws.2) ws.1) outsideShake (wallet kz.2.1.1 kz.2.2 Q) (family.parsed kz.2.2) log)

theorem rawEnrollmentAccept_eq (valid : base.transfer.Valid)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment base.transfer.bx (secret • p256Generator))
    (pre : family.issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client BbsEphRawPresentation)
    (log : SigningLog) (T U V : Nat) :
    family.rawEnrollmentAccept (profile := profile) valid outside secret outsideShake enrollment pre wallet log =
      (registeredEnrollmentGames (profile := profile) base.pedersen family.verifier family.parsed family.nonceBytes
        tomGT tomHT valid base.layout.deviceAttribute.bits outside secret outsideShake enrollment
        base.layout.layout.limbsSignedIndex pre wallet log T U V base.generators).accept := by
  unfold rawEnrollmentAccept registeredEnrollmentGames
  dsimp only
  apply bind_congr
  intro kz
  let draw : ProbComp (World limbs base.transfer.reps × SeedTable) := do
    let s ← $ᵗ SeedTable
    let w ← $ᵗ World limbs base.transfer.reps
    pure (w, s)
  refine congrArg (fun (f : PairReport RawTrace → Bool) => f <$>
    (draw >>= fun ws => observedExperiment (profile := profile) base.pedersen (family.verifier kz.2.2) secret
      (sha (bbsOutside outside ws.2) ws.1) outsideShake (wallet kz.2.1.1 kz.2.2 (secret • p256Generator))
      (family.parsed kz.2.2) log)) ?_
  funext report
  exact (family.score_eq (profile := profile) valid kz.1 base.layout.deviceAttribute.bits kz.2.2 report.2.1).symm


/-- The pinned six-game authentication bound on the actual unrestricted
    raw full event. Each named game and loss uses the original pinned draw. -/
theorem enrolled_public_full_bound
    (valid : base.transfer.Valid) (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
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
    (ht hx T U hb V : Nat) :
    let signedIndex := base.layout.layout.limbsSignedIndex
    let width := base.layout.deviceAttribute.bits
    let cost := qH + registeredVerifierShaCharge profile limbs base.transfer.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let Q := secret • p256Generator
    let Z := IssuedSearchState (↥keys → BindingDigest) K State Nonce L
    let setup : ProbComp Z := publicIssuedState (I := family.issuerModel) keys Q signedIndex enrollment.issuedLimbs pre
    let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) base.pedersen family.verifier family.parsed
      (bbsOutsideBytes z.1) secret outsideShake wallet [] z.2.2.1.1 z.2.2.2
    let coeffs := fun (z : Z) => bbsRelationVectorsAt (profile := profile) base.pedersen family.verifier family.nonceBytes tomGT tomHT valid
      width (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2
    let strong := fun (z : Z) => registeredStrongDraw (profile := profile) base.pedersen (family.verifier z.2.2.2) tomGT tomHT valid
      z.2.1 width (family.nonceBytes z.2.2.2) (bbsOutsideBytes z.1) outsideShake (family.parsed z.2.2.2)
      (wallet z.2.2.1.1 z.2.2.2) secret fallbackMessage
    let ext := $ᵗ (↥keys → BindingDigest)
    let game := fun x => registeredEnrollmentGames (profile := profile) base.pedersen family.verifier family.parsed family.nonceBytes tomGT tomHT valid
      width (bbsOutsideBytes x) secret outsideShake enrollment signedIndex pre wallet [] T U V base.generators
    let e := (adv (ext >>= fun x => family.rawEnrollmentAccept (profile := profile) valid
      (bbsOutsideBytes x) secret outsideShake enrollment pre wallet [])).toReal
    let loss := scarcityAllowance limbs base.transfer.reps base.transfer.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs base.transfer.reps (Fintype.card (PARoles profile)) ht hx T U
    let localLoss :=
      (adv (setup >>= strong) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (relExp [tomGT,tomHT] (setup >>= fun z => (fun r => (coeffs z r).1) <$> run z)) +
       adv (relExp [base.pedersen.Y0,base.pedersen.Y1] (setup >>= fun z => (fun r => (coeffs z r).2) <$> run z))) +
      (deviceTrialLoss limbs T U (Fintype.card (PARoles profile)) (cost+cost) +
       V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)))
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((min 1 localLoss).toReal + (adv (ext >>= fun x => (game x).forge)).toReal +
       (adv (ext >>= fun x => (game x).key)).toReal + (adv (ext >>= fun x => (game x).relation)).toReal +
       ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) + e / (2^128 : Nat)) := by
  intro signedIndex width cost
  obtain ⟨footprint, bound⟩ := enrolled_public_authentication (profile := profile) base.pedersen
    family.verifier family.parsed family.nonceBytes
    (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
    tomGT tomHT valid width secret nonzero outsideShake enrollment signedIndex pre wallet fallbackMessage
    qH qG s signBudget shaBudget shakeBudget ht hx T U hb V base.generators family.generators
    (fun n o _ => family.domOK n o) (fun n o _ => family.coreDecoded n o) family.positions
    (fun k n => family.framed (profile := profile) valid k width n)
  refine ⟨footprint, fun keys incl => ?_⟩
  intro Q Z setup run coeffs strong ext game e loss localLoss
  have acceptEq : (ext >>= fun x => family.rawEnrollmentAccept (profile := profile) valid
      (bbsOutsideBytes x) secret outsideShake enrollment pre wallet []) =
      (ext >>= fun x => (game x).accept) := by
    apply bind_congr
    intro x
    exact family.rawEnrollmentAccept_eq (profile := profile) valid (bbsOutsideBytes x) secret
      outsideShake enrollment pre wallet [] T U V
  have rate : e = (adv (ext >>= fun x => (game x).accept)).toReal :=
    congrArg (fun (draw : ProbComp Bool) => (adv draw).toReal) acceptEq
  rw [rate]
  exact bound keys incl

end Enrolled

end ConfiguredRawFamily

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.score_eq
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.physical_original_score
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.physicalRegistrationEvent_eq
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.kept_recovery_bound
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.enrolled_public_full_bound

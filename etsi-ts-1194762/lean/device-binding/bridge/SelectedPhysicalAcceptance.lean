-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import ConfiguredRawAuthentication
import DeviceBinding.SocketBbsChallenge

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

/-- Registration, sampled nonce, enrolled issuer, and freshness at the
    selected device statement's actual signing message. -/
def selectedPhysicalGuard (k : K) (width : Nat) (n : Nonce) (log : SigningLog)
    (out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native) : Prop :=
  let v := family.decoded n
  (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement out)).nonce = family.nonceBytes n ∧
  DeviceRegistrationMatches width limbs v.codec.request.params profile base.transfer ∧
  Signing.MessageFresh log (innerMessage base.pedersen v out) ∧ v.core.pk ((v.scalar 0).statement out) =
    family.issuerModel.pk k

noncomputable def selectedDeviceReply (valid : base.transfer.Valid) (trace : RawTrace) :
    DeviceAnswer profile limbs base.transfer.reps base.transfer.bc :=
  let project := Signing.rawDeviceTupleEquiv profile limbs base.transfer.reps base.transfer.bc
    (valid.challengeMax.trans (by decide))
  (project (trace.1.binding, trace.1.words)).1

/-- The selected BBS and EPH score of the actual raw output. Slot zero reads
    the original observed scalar, and the device reads the original digest
    and device reply. -/
noncomputable def selectedPhysicalScore (valid : base.transfer.Valid) (k : K) (width : Nat)
    (n : Nonce) (trace : RawTrace) : Bool := by
  classical
  exact match family.readRaw n trace.1.output with
    | none => false
    | some out =>
      let v := family.decoded n
      decide (family.selectedPhysicalGuard (profile := profile) k width n trace.2 out) &&
      (v.scalar 0).fs.accepts ((v.scalar 0).statement out) ((v.scalar 0).proof out) (trace.1.scalars 0) &&
      checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative trace.1.inner) base.pedersen
        (selectedDeviceReply (profile := profile) valid trace) out.retained.retained.2.statement out.retained.retained.2.wire

/-- The one-way inputs for the selected score. A source proof can supply
    the two byte-verifier checks through the existing selected-pair transfer.
    The observer matches the scalar at the selected proof's exact payload,
    the inner digest, and the device binding and derivation replies. -/
def SelectedPhysicalPremises (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce) (trace : RawTrace) : Prop :=
  ∃ out, family.readRaw n trace.1.output = some out ∧
    family.selectedPhysicalGuard (profile := profile) k width n trace.2 out ∧
    checkBbsVerifierInput family.pairing family.bp2 base.hashToScalar out.bbs = true ∧
    trace.1.scalars 0 = out.bbs.proof.c.val ∧
    checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative trace.1.inner) base.pedersen
      (selectedDeviceReply (profile := profile) valid trace) out.retained.retained.2.statement out.retained.retained.2.wire = true

/-- The selected score consumes the native BBS algebraic checks and the
    actual observed scalar. The verifier proof can use the trial's hash. -/
theorem selectedPhysicalScore_of_observed_checks (valid : base.transfer.Valid) (k : K) (width : Nat)
    (n : Nonce) (trace : RawTrace)
    (out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native)
    (read : family.readRaw n trace.1.output = some out)
    (guard : family.selectedPhysicalGuard (profile := profile) k width n trace.2 out)
    (challengeHash : BbsHashToScalar)
    (bbs : checkBbsVerifierInput family.pairing family.bp2 challengeHash out.bbs = true)
    (reply : trace.1.scalars 0 = out.bbs.proof.c.val)
    (device : checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative trace.1.inner) base.pedersen
      (selectedDeviceReply (profile := profile) valid trace) out.retained.retained.2.statement
      out.retained.retained.2.wire = true) :
    family.selectedPhysicalScore (profile := profile) valid k width n trace = true := by
  classical
  let request := (family.registration.atNonce (family.nonce n)).native
  let v := family.decoded n
  have slot : (v.scalar 0).fs.accepts ((v.scalar 0).statement out) ((v.scalar 0).proof out) (trace.1.scalars 0) = true := by
    change (bbsPortFs request.bbsPortRequest (request.pairingData family.pairing family.bp2)).accepts
      (BbsPortStatement.ofNative L coreCount out.bbs.statement) out.bbs.proof (trace.1.scalars 0) = true
    rw [reply, bbsPortFs_accepts, (readBbsVerifierInput_fitsPort out.bbsRead).2]
    have checks := (checkBbsVerifierInput_iff family.pairing family.bp2 challengeHash out.bbs).mp bbs
    change ((Agm.Bbs.fs ⟨family.pairing, family.bp2, request.issuer⟩).checks out.bbs.statement out.bbs.proof &&
      decide (out.bbs.proof.c = out.bbs.proof.c)) = true
    rw [← out.issuer]
    simp only [checks.1, decide_true, Bool.and_self]
  unfold selectedPhysicalScore
  rw [read]
  change ((decide (family.selectedPhysicalGuard (profile := profile) k width n trace.2 out) &&
      (v.scalar 0).fs.accepts ((v.scalar 0).statement out) ((v.scalar 0).proof out) (trace.1.scalars 0)) &&
    checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative trace.1.inner) base.pedersen
      (selectedDeviceReply (profile := profile) valid trace) out.retained.retained.2.statement out.retained.retained.2.wire) =
    true
  simp only [decide_eq_true guard, slot, device, Bool.and_self]

/-- The selected score from a matched source read and the original
    physical observation. -/
theorem selectedPhysicalScore_of_matched_read (valid : base.transfer.Valid) (k : K) (width : Nat)
    (n : Nonce) (trace : RawTrace)
    (matched : family.SelectedPhysicalPremises (profile := profile) valid k width n trace) :
    family.selectedPhysicalScore (profile := profile) valid k width n trace = true := by
  obtain ⟨out, read, guard, bbs, reply, device⟩ := matched
  exact family.selectedPhysicalScore_of_observed_checks (profile := profile) valid k width n trace
    out read guard base.hashToScalar bbs reply device

/-- On support of the same original physical pass the score can use the
    physical signer log returned by the execution. -/
theorem selectedPhysical_of_original_pass (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (secret : P256Scalar)
    (wallet : OracleComp Client BbsEphRawPresentation)
    (pass : (RawTrace × ReplayMemo) × SigningLog)
    (supported : pass ∈ support ((simulateQ (Signing.signingImpl p256XModOrder p256Generator
      (InnerDigestSigning.p256Representative ∘ table) secret)
      (fixedClient table shake (tapePass (observePublicPass (profile := profile) base.pedersen
        (family.verifier n) (family.parsed n) wallet) (fixedTape.empty, fun _ => none)))).run []))
    (matched : family.SelectedPhysicalPremises (profile := profile) valid k width n pass.1.1) :
    family.selectedPhysicalScore (profile := profile) valid k width n (pass.1.1.1, pass.2) = true := by
  have hLog := original_tape_log_exact table shake secret
    (observePublicPass (profile := profile) base.pedersen (family.verifier n) (family.parsed n) wallet) pass supported
  rw [← hLog]
  exact family.selectedPhysicalScore_of_matched_read (profile := profile) valid k width n pass.1.1 matched

/-- The one-way matched-read premise transfers the source event on the same
    original draw. The source predicate may be full byte acceptance followed
    by its certified selected-entry projection. -/
theorem source_acceptance_le_selected_physical {Trial : Type} (run : ProbComp Trial)
    (k : Trial → K) (n : Trial → Nonce) (trace : Trial → RawTrace) (sourceAccepts : Trial → Prop)
    (valid : base.transfer.Valid) (width : Nat)
    (matchOnAcceptance : ∀ t ∈ support run, sourceAccepts t →
      family.SelectedPhysicalPremises (profile := profile) valid (k t) width (n t) (trace t)) :
    Pr{let t ← run}[sourceAccepts t] ≤
      Pr{let t ← run}[family.selectedPhysicalScore (profile := profile) valid (k t) width (n t) (trace t) = true] := by
  apply prEvent_mono_of_support
  intro t supported accepted
  exact family.selectedPhysicalScore_of_matched_read (profile := profile) valid (k t) width (n t) (trace t)
    (matchOnAcceptance t supported accepted)

/-- For a successful actual raw read, the pinned fixed observer supplies
    the slot-zero reply at the exact original BBS challenge preimage. -/
theorem fixedObservation_selected_scalar (n : Nonce) (shaFn : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (raw : BbsEphRawPresentation)
    (out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native)
    (read : family.readRaw n raw = some out) :
    (fixedObservation (profile := profile) base.pedersen (family.verifier n) shaFn shake (family.parsed n) raw).scalars 0 =
      (bbsChallengeReplyAt shaFn out.bbs.challengePayload).val := by
  let request := (family.registration.atNonce (family.nonce n)).native
  let real := family.fallback n
  let issuer := real.configuredPublicKey family.bp2
  let honest := (real.configuredIssuerModel_agrees family.bp2 family.keyGen family.key family.sign).1
  let v := family.decoded n
  let get := fun x => (family.readRaw n x).getD real
  have hKeys := (bbsEphPreNonceVerifier_keys (I := family.issuerModel) request family.pairing family.bp2
    (family.otherScalar n) issuer honest family.nondegenerate (family.otherPlugins n) (family.outsideChecks n) out).1
  have address : keys (family.verifier n).codec (family.verifier n).scalar (family.verifier n).device 0 raw =
      .inl (bytes bbsChallengeDst, bytes out.bbs.challengePayload) := by
    change keys (v.onRaw get).codec (v.onRaw get).scalar (v.onRaw get).device 0 raw = _
    rw [nativeKeys_onRaw]
    simp only [get, read, Option.getD_some]
    exact hKeys
  have observed : registeredScalarAddress base.pedersen (family.verifier n) 0 raw =
      (bytes bbsChallengeDst, bytes out.bbs.challengePayload) := Sum.inl.inj address
  change (let (dst, msg) := registeredScalarAddress base.pedersen (family.verifier n) 0 raw
    bbsScalarView (toFieldWord (fixedExpand shaFn msg dst))) = _
  rw [observed, bbsChallengeReplyAt_val]

/-- The six-game theorem's unchanged full score requires the outside check
    and both remaining scalar checks on the same retained output. The
    challenge equalities remain mandatory even with trivial slot checks. -/
theorem fullScore_requires_other_checks (valid : base.transfer.Valid) (k : K) (width : Nat)
    (n : Nonce) (trace : RawTrace)
    (full : family.rawScore (profile := profile) valid k width n trace = true) :
    ∃ out, family.readRaw n trace.1.output = some out ∧ family.outsideChecks n out = true ∧
      ∀ i : Fin 2, let port := family.otherScalar n i
        port.fs.accepts (port.statement out) (port.proof out) (trace.1.scalars i.succ) = true ∧
        port.fs.chal (port.statement out) (port.proof out) = trace.1.scalars i.succ := by
  cases h : family.readRaw n trace.1.output with
  | none =>
    simp [ConfiguredRawFamily.rawScore, h] at full
  | some out =>
    simp only [ConfiguredRawFamily.rawScore, h] at full
    unfold registeredScore innerScore nativeAccepts at full
    have gate := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp full).1).1
    have allChecks := (Bool.and_eq_true_iff.mp full).2
    refine ⟨out, rfl, gate, fun i => ?_⟩
    have check := (List.all_eq_true.mp allChecks) i.succ.castSucc (by simp)
    let port := family.otherScalar n i
    have checked : port.fs.accepts (port.statement out) (port.proof out) (trace.1.scalars i.succ) = true := by
      fin_cases i <;> exact check
    exact ⟨checked, of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2⟩

/-- Use the actual raw read as the outside gate of a separate verifier
    instance. Its issuer, proof ports, and public observation stay fixed. -/
def readerOnlyOutside : ConfiguredRawFamily base template Nonce K PairingTarget :=
  { family with outsideChecks := fun _ _ => true }

/-- The actual read supplies the outside gate of the reader-only verifier.
    The two compact scalar checks remain required at their observed replies. -/
theorem readerOnlyFull_of_selected_and_scalar (valid : base.transfer.Valid) (k : K) (width : Nat)
    (n : Nonce) (trace : RawTrace)
    (out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native)
    (read : family.readRaw n trace.1.output = some out)
    (selected : family.selectedPhysicalScore (profile := profile) valid k width n trace = true)
    (other : ∀ i : Fin 2, let port := family.otherScalar n i
      port.fs.accepts (port.statement out) (port.proof out) (trace.1.scalars i.succ) = true) :
    family.readerOnlyOutside.rawScore (profile := profile) valid k width n trace = true := by
  classical
  let v := family.readerOnlyOutside.decoded n
  let arguments : Fin 4 → Nat ⊕ DeviceAnswer profile limbs base.transfer.reps base.transfer.bc :=
    Fin.lastCases (.inr (selectedDeviceReply (profile := profile) valid trace)) (fun i => .inl (trace.1.scalars i))
  let check := fun i =>
    nativeCheckAt (profile := profile) v.codec v.scalar v.device p256_order_annihilates
      (fun _ => InnerDigestSigning.p256Representative trace.1.inner) base.pedersen tomGT tomHT i out (arguments i)
  simp only [selectedPhysicalScore, read] at selected
  obtain ⟨registration, bbs⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp selected).1
  have device := (Bool.and_eq_true_iff.mp selected).2
  have hRead : family.readerOnlyOutside.readRaw n trace.1.output = some out := read
  simp only [ConfiguredRawFamily.rawScore, hRead]
  unfold registeredScore innerScore nativeAccepts
  change (true && decide (family.selectedPhysicalGuard (profile := profile) k width n trace.2 out) &&
    (List.finRange 4).all check) = true
  rw [registration]
  simp only [Bool.and_self, Bool.true_and]
  apply List.all_eq_true.mpr
  intro i _
  fin_cases i
  · exact bbs
  · exact other 0
  · exact other 1
  · exact decide_eq_true ((checkConcreteEPH_iff _ _ _ _ _).mp device)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.selectedPhysicalScore_of_matched_read
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.selectedPhysical_of_original_pass
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.source_acceptance_le_selected_physical
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.fixedObservation_selected_scalar
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.fullScore_requires_other_checks

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.readerOnlyFull_of_selected_and_scalar

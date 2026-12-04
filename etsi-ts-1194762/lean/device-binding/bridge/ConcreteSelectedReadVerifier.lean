-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import ReadOnlySourceAuthentication
import DeviceBinding.RegisteredVerifierReads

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

local notation "RawObs" => InnerDigestNative.Observation BbsEphRawPresentation limbs base.transfer.reps
local notation "ReadObserver" => Nonce → BbsEphRawPresentation → OracleComp VerifierReads (Option RawObs)

/-- The selected verifier's public checks after parsing and observation.
    The signing log is only used by the game for freshness. -/
noncomputable def selectedPublicChecks (valid : base.transfer.Valid) (pk : family.issuerModel.PK)
    (width : Nat) (n : Nonce) (obs : RawObs)
    (out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native) : Bool := by
  classical
  let v := family.decoded n
  exact decide ((DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement out)).nonce = family.nonceBytes n ∧
      DeviceRegistrationMatches width limbs v.codec.request.params profile base.transfer ∧
      v.core.pk ((v.scalar 0).statement out) = pk) &&
    (v.scalar 0).fs.accepts ((v.scalar 0).statement out) ((v.scalar 0).proof out) (obs.scalars 0) &&
    checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative obs.inner) base.pedersen
      (selectedDeviceReply (profile := profile) valid (obs, [])) out.retained.retained.2.statement
      out.retained.retained.2.wire

private noncomputable def selectedReadUsing (observe : ReadObserver) (valid : base.transfer.Valid)
    (width : Nat) (pk : family.issuerModel.PK) (n : Nonce) (raw : BbsEphRawPresentation) :
    OracleComp VerifierReads (Option ByteArray) :=
  match family.readRaw n raw with
  | none => pure none
  | some out => do
    let obs ← observe n raw
    pure (obs.bind (fun replies =>
      if family.selectedPublicChecks (profile := profile) valid pk width n replies out then
        some (innerMessage base.pedersen (family.decoded n) out)
      else none))

private theorem selectedReadUsing_spec (observe : ReadObserver)
    (observed : ∀ n table sh raw, evalVerifierReads table sh (observe n raw) =
      some (fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw))
    (valid : base.transfer.Valid) (pk : family.issuerModel.PK) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : BbsEphRawPresentation) (message : ByteArray) :
    evalVerifierReads table sh (family.selectedReadUsing (profile := profile) observe valid width pk n raw) = some message ↔
      ∃ out, family.readRaw n raw = some out ∧ message = innerMessage base.pedersen (family.decoded n) out ∧
        family.selectedPublicChecks (profile := profile) valid pk width n
          (fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw) out = true := by
  cases h : family.readRaw n raw with
  | none =>
    simp [selectedReadUsing, h, evalVerifierReads, simulateQ_pure]
  | some out =>
    have reply := observed n table sh raw
    simp only [evalVerifierReads] at reply
    simp only [selectedReadUsing, h, evalVerifierReads, simulateQ_bind, simulateQ_pure, reply]
    let obs := fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw
    let m := innerMessage base.pedersen (family.decoded n) out
    let checks := family.selectedPublicChecks (profile := profile) valid pk width n obs out
    have rhs :
        (∃ o : BbsEphOutput (family.registration.atNonce (family.nonce n)).native,
          some out = some o ∧ message = innerMessage base.pedersen (family.decoded n) o ∧
          family.selectedPublicChecks (profile := profile) valid pk width n obs o = true) ↔
        message = m ∧ checks = true := by
      constructor
      · rintro ⟨o, equal, target, good⟩
        cases Option.some.inj equal
        exact ⟨target, good⟩
      · rintro ⟨target, good⟩
        exact ⟨out, rfl, target, good⟩
    rw [rhs]
    change (if checks = true then some m else none) = some message ↔ message = m ∧ checks = true
    by_cases ok : checks = true
    · simpa only [ok, ↓reduceIte, Option.some.injEq, and_true] using (eq_comm (a := m) (b := message))
    · simp [ok]

private theorem selectedPhysicalScore_of_public_checks
    (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce) (obs : RawObs) (log : SigningLog)
    (out : BbsEphOutput (family.registration.atNonce (family.nonce n)).native)
    (read : family.readRaw n obs.output = some out)
    (checked : family.selectedPublicChecks (profile := profile) valid (family.issuerModel.pk k) width n obs out = true)
    (fresh : Signing.MessageFresh log (innerMessage base.pedersen (family.decoded n) out)) :
    family.selectedPhysicalScore (profile := profile) valid k width n (obs, log) = true := by
  classical
  simp only [selectedPublicChecks, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨nonce, configuration, issuer⟩, bbs⟩, eph⟩ := checked
  have guard : family.selectedPhysicalGuard (profile := profile) k width n log out :=
    ⟨nonce, configuration, fresh, issuer⟩
  have device : checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative obs.inner) base.pedersen
      (selectedDeviceReply (profile := profile) valid (obs, log)) out.retained.retained.2.statement
      out.retained.retained.2.wire = true := eph
  unfold selectedPhysicalScore
  change (match family.readRaw n obs.output with
    | none => false
    | some decoded =>
      let v := family.decoded n
      (decide (family.selectedPhysicalGuard (profile := profile) k width n log decoded) &&
        (v.scalar 0).fs.accepts ((v.scalar 0).statement decoded) ((v.scalar 0).proof decoded) (obs.scalars 0)) &&
        checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative obs.inner) base.pedersen
          (selectedDeviceReply (profile := profile) valid (obs, log))
          decoded.retained.retained.2.statement decoded.retained.retained.2.wire) = true
  rw [read]
  simp only [decide_eq_true guard, bbs, device, Bool.and_self]

private theorem selectedReadUsing_sound (observe : ReadObserver)
    (observed : ∀ n table sh raw, evalVerifierReads table sh (observe n raw) =
      some (fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw))
    (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : BbsEphRawPresentation)
    (log : SigningLog) (message : ByteArray)
    (accept : evalVerifierReads table sh
      (family.selectedReadUsing (profile := profile) observe valid width (family.issuerModel.pk k) n raw) = some message)
    (fresh : Signing.MessageFresh log message) :
    family.selectedPhysicalScore (profile := profile) valid k width n
      (fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw, log) = true := by
  obtain ⟨out, read, target, checked⟩ := (family.selectedReadUsing_spec (profile := profile) observe observed valid
    (family.issuerModel.pk k) width n table sh raw message).mp accept
  rw [target] at fresh
  exact family.selectedPhysicalScore_of_public_checks (profile := profile) valid k width n _ log out read checked fresh

/-- Actual selected registered verification with read-only public access. -/
noncomputable def concreteSelectedReadVerifier (valid : base.transfer.Valid) (width : Nat) :
    family.issuerModel.PK → Nonce → BbsEphRawPresentation → OracleComp VerifierReads (Option ByteArray) :=
  family.selectedReadUsing (profile := profile)
    (fun n => registeredVerifierReads (profile := profile) base.pedersen (family.verifier n) (family.parsed n))
    valid width

/-- Acceptance yields the exact retained message and the checked socket pair. -/
theorem concreteSelectedReadVerifier_spec
    (valid : base.transfer.Valid) (pk : family.issuerModel.PK) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : BbsEphRawPresentation) (message : ByteArray) :
    evalVerifierReads table sh (family.concreteSelectedReadVerifier (profile := profile) valid width pk n raw) = some message ↔
      ∃ out, family.readRaw n raw = some out ∧ message = innerMessage base.pedersen (family.decoded n) out ∧
        family.selectedPublicChecks (profile := profile) valid pk width n
          (fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw) out = true :=
  family.selectedReadUsing_spec (profile := profile)
    (fun n => registeredVerifierReads (profile := profile) base.pedersen (family.verifier n) (family.parsed n))
    (fun n table sh input => registeredVerifierReads_eval (profile := profile) base.pedersen (family.verifier n)
      (family.parsed n) input table sh)
    valid pk width n table sh raw message

/-- Freshness of the accepted retained message, against the physical signer
    log, yields the selected physical score in that same public world. -/
theorem concreteSelectedReadVerifier_sound
    (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : BbsEphRawPresentation)
    (log : SigningLog) (message : ByteArray)
    (accept : evalVerifierReads table sh
      (family.concreteSelectedReadVerifier (profile := profile) valid width (family.issuerModel.pk k) n raw) = some message)
    (fresh : Signing.MessageFresh log message) :
    family.selectedPhysicalScore (profile := profile) valid k width n
      (fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw, log) = true :=
  family.selectedReadUsing_sound (profile := profile)
    (fun n => registeredVerifierReads (profile := profile) base.pedersen (family.verifier n) (family.parsed n))
    (fun n table sh input => registeredVerifierReads_eval (profile := profile) base.pedersen (family.verifier n)
      (family.parsed n) input table sh)
    valid k width n table sh raw log message accept fresh

open ShakeFork.Counting AuxiliaryXmd AuxiliaryTrials ENNReal

/-- The selected verifier's actual read-only acceptance and freshness event
    has the same six-game bound on the original wallet and signer run. -/
theorem concrete_selected_read_lazy_bound
    {State : Type} [SampleableType Nonce]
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
    (ht hx T U hb V : Nat) :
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
    let actual := enrolledReadVerifier family.issuerModel
      (family.concreteSelectedReadVerifier (profile := profile) valid width) secret outsideShake signedIndex
      enrollment.issuedLimbs pre wallet []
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
  intro signedIndex width padded paddedTail P cost
  obtain ⟨footprint, bound⟩ := family.selected_lazy_bound (profile := profile) payload valid bitsMatch paramsMatch
    secret nonzero outsideShake enrollment pre wallet fallbackMessage qH qG s
    signBudget shaBudget shakeBudget ht hx T U hb V
  refine ⟨footprint, fun keys incl => ?_⟩
  have selectedBound := bound keys incl
  intro Q Z setup run coeffs strong ext game actual p loss localLoss
  let selected := fun k n => family.selectedPhysicalScore (profile := profile) valid k width n
  let selectedProgram := enrolledScoreProgram (profile := profile) base.pedersen family.verifier family.parsed selected
    secret outsideShake signedIndex enrollment.issuedLimbs pre wallet []
  let e := (adv (Prod.fst <$> runPublic selectedProgram (fun _ => none))).toReal
  let read := family.concreteSelectedReadVerifier (profile := profile) valid width
  have included := enrolledReadVerifier_le_selected (profile := profile) base.pedersen family.verifier family.parsed read selected
    secret outsideShake signedIndex enrollment.issuedLimbs pre wallet []
    (family.concreteSelectedReadVerifier_sound (profile := profile) valid · width)
  have top : adv (Prod.fst <$> runPublic selectedProgram (fun _ => none)) ≠ ⊤ :=
    lt_top_iff_ne_top.mp ((prEvent_le_one _).trans_lt (by simp))
  have rate : p ≤ e := ENNReal.toReal_mono top included
  exact authentication_bound_of_event_le ENNReal.toReal_nonneg rate (by positivity) (by positivity) selectedBound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.concreteSelectedReadVerifier_spec
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.concreteSelectedReadVerifier_sound
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.concrete_selected_read_lazy_bound

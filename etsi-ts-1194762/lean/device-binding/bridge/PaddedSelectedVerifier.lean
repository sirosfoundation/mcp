-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import SelectedPhysicalAcceptance
import DeviceBinding.SelectedEnrolledAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

abbrev PaddedPresentation := BbsEphRawPresentation × (Fin 2 → Nat)

private def paddingPort (payload : ByteArray) (i : Fin 2) : ScalarVerifierPort PaddedPresentation where
  Stmt := Unit
  Proof := Nat
  Commit := Unit
  fs := ⟨fun _ _ => true, fun _ _ => (), fun _ c => c⟩
  statement _ := ()
  proof output := output.2 i
  payload _ _ := payload
  payload_inj := by rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ _; exact ⟨rfl, rfl⟩

private def paddingMeaning : Meaning BLSScalar BlsG1 Unit where
  commits _ := []
  iss _ _ := True
  Wit := Unit
  rel _ _ _ := True
  Brk := Empty
  breaks _ bad := nomatch bad

private def paddingPlugin (payload : ByteArray) (i : Fin 2) (pg : PedGens BlsG1) :
    ScalarPluginPort (paddingPort payload i) pg where
  meaning := paddingMeaning
  extract _ _ _ := .inl ([], ())
  sound _ _ _ _ := ⟨List.Forall₂.nil, fun _ => trivial⟩
  wire _ := []

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

noncomputable def paddingOutside (preserveOutside : Bool) (n : Nonce) (raw : BbsEphRawPresentation) : Bool :=
  if preserveOutside then (family.verifier n).ok raw else (family.readRaw n raw).isSome

/-- The selected BBS and EPH ports keep their original inputs and proof
    meanings. Each auxiliary port checks the value actually carried by
    the padded wallet at its fixed address. -/
noncomputable def paddedVerifier (payload : Fin 2 → ByteArray) (preserveOutside : Bool) (n : Nonce) :
    PreNonceVerifier BlsG1 TomPoint PaddedPresentation limbs coreCount L base.transfer
      family.issuerModel base.pedersen :=
  let registered := (family.verifier n).onRaw (Prod.fst : PaddedPresentation → BbsEphRawPresentation)
  let ports : Fin 3 → ScalarVerifierPort PaddedPresentation :=
    Fin.cases (registered.scalar 0) (fun i => paddingPort (payload i) i)
  { codec := registered.codec
    device := registered.device
    scalar := ports
    core := by simpa only [ports, Fin.cases_zero] using registered.core
    plugins := fun i => by simpa only [ports, Fin.cases_succ] using paddingPlugin (payload i) i base.pedersen
    ok := fun o => family.paddingOutside preserveOutside n o.1 }

noncomputable def paddedParsed (payload : Fin 2 → ByteArray) (preserveOutside : Bool) (n : Nonce) :
    ParsedBindingTail base.pedersen (family.paddedVerifier payload preserveOutside n) where
  tail o := (family.parsed n).tail o.1
  sameBytes o := (family.parsed n).sameBytes o.1

theorem paddedAddress_core (payload : Fin 2 → ByteArray) (preserveOutside : Bool) (n : Nonce)
    (out : PaddedPresentation) :
    registeredScalarAddress base.pedersen (family.paddedVerifier payload preserveOutside n) 0 out =
      registeredScalarAddress base.pedersen (family.verifier n) 0 out.1 := rfl

theorem paddedAddress_other (payload : Fin 2 → ByteArray) (preserveOutside : Bool) (n : Nonce)
    (out : PaddedPresentation) (i : Fin 2) :
    registeredScalarAddress base.pedersen (family.paddedVerifier payload preserveOutside n) i.succ out =
      (mixedScalarDST i.succ, payload i) := by
  fin_cases i <;> rfl

local notation "PaddedObs" => InnerDigestNative.Observation PaddedPresentation limbs base.transfer.reps
local notation "RawObs" => InnerDigestNative.Observation BbsEphRawPresentation limbs base.transfer.reps

/-- The ordinary fixed observer gives the padded auxiliary ports exactly
    the two lookups made by the wallet. -/
theorem paddedFixed_other (payload : Fin 2 → ByteArray) (preserveOutside : Bool) (n : Nonce)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (out : PaddedPresentation) (i : Fin 2) :
    (fixedObservation (profile := profile) base.pedersen (family.paddedVerifier payload preserveOutside n) table shake
      (family.paddedParsed payload preserveOutside n) out).scalars i.succ = padAnswer table payload i := by
  let addr := registeredScalarAddress base.pedersen (family.paddedVerifier payload preserveOutside n) i.succ out
  change bbsScalarView (toFieldWord (fixedExpand table addr.2 addr.1)) = _
  simp only [addr, family.paddedAddress_other, padAnswer]

/-- All selected replies keep their original values. Auxiliary scalar
    addresses do not enter the BBS challenge, inner message or device tail. -/
theorem paddedFixed_selected_fields (payload : Fin 2 → ByteArray) (preserveOutside : Bool) (n : Nonce)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (out : PaddedPresentation) :
    let before := fixedObservation (profile := profile) base.pedersen (family.verifier n) table shake (family.parsed n) out.1
    let after := fixedObservation (profile := profile) base.pedersen (family.paddedVerifier payload preserveOutside n)
      table shake (family.paddedParsed payload preserveOutside n) out
    after.output.1 = before.output ∧ after.scalars 0 = before.scalars 0 ∧
      after.inner = before.inner ∧ after.binding = before.binding ∧ after.words = before.words :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The selected score is insensitive to the two auxiliary scalar replies. -/
theorem selectedScore_same_replies (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (a b : RawObs) (log : SigningLog)
    (output : a.output = b.output) (scalarZero : a.scalars 0 = b.scalars 0)
    (inner : a.inner = b.inner) (binding : a.binding = b.binding) (words : a.words = b.words) :
    family.selectedPhysicalScore (profile := profile) valid k width n (a, log) =
      family.selectedPhysicalScore (profile := profile) valid k width n (b, log) := by
  cases a
  cases b
  dsimp only at output scalarZero inner binding words
  subst_vars
  simp only [selectedPhysicalScore, selectedDeviceReply, scalarZero]

/-- At the same observation and signing log, the selected score accounts for
    every check of the padded verifier once the wallet carries its own actual
    two replies. The exterior gate is the stated chosen gate. -/
theorem paddedScore_eq_of_replies (payload : Fin 2 → ByteArray) (preserveOutside : Bool)
    (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (obs : PaddedObs) (log : SigningLog) (replies : ∀ i : Fin 2, obs.output.2 i = obs.scalars i.succ) :
    registeredScore (profile := profile) base.pedersen (family.paddedVerifier payload preserveOutside n)
      tomGT tomHT valid k width (family.nonceBytes n) (obs, log) =
      (family.paddingOutside preserveOutside n obs.output.1 &&
        family.selectedPhysicalScore (profile := profile) valid k width n (obs.onRead Prod.fst, log)) := by
  classical
  let v := family.decoded n
  let pv := family.paddedVerifier payload preserveOutside n
  let trace := (obs.onRead Prod.fst, log)
  let get := (family.readRaw n obs.output.1).getD (family.fallback n)
  let answer := selectedDeviceReply (profile := profile) valid trace
  let msgHash := fun _ : ByteArray => InnerDigestSigning.p256Representative obs.inner
  let next : Fin 4 → Nat ⊕ DeviceAnswer profile limbs base.transfer.reps base.transfer.bc :=
    Fin.lastCases (.inr answer) (fun i => .inl (obs.scalars i))
  let slot := fun i =>
    nativeCheckAt (profile := profile) pv.codec pv.scalar pv.device p256_order_annihilates
      msgHash base.pedersen tomGT tomHT i obs.output (next i)
  unfold registeredScore innerScore nativeAccepts
  change ((family.paddingOutside preserveOutside n obs.output.1 &&
    decide (family.selectedPhysicalGuard (profile := profile) k width n log get)) &&
    (List.finRange 4).all slot) = _
  cases read : family.readRaw n obs.output.1 with
  | none =>
    have closed : family.paddingOutside preserveOutside n obs.output.1 = false := by
      cases preserveOutside <;>
        simp [paddingOutside, ConfiguredRawFamily.verifier, PreNonceVerifier.onRawOrReject, read]
    rw [closed]
    rfl
  | some out =>
    have getEq : get = out := by simp [get, read]
    let bbs := (v.scalar 0).fs.accepts ((v.scalar 0).statement out) ((v.scalar 0).proof out) (obs.scalars 0)
    let device := checkConcreteEPH msgHash base.pedersen answer out.retained.retained.2.statement
      out.retained.retained.2.wire
    have core : slot 0 = bbs := by
      change (v.scalar 0).fs.accepts ((v.scalar 0).statement get) ((v.scalar 0).proof get) (obs.scalars 0) = bbs
      rw [getEq]
    have eph : slot (Fin.last 3) = device := by
      change decide (nativeDeviceChecks p256_order_annihilates msgHash base.pedersen tomGT tomHT
        (v.codec.nativeStatement (v.device.statement get) base.transfer.bx)
        (⟨v.codec.nativeFirst (v.device.statement get) (v.device.first get), v.device.response get⟩, answer)) = device
      rw [getEq, Bool.eq_iff_iff, decide_eq_true_eq]
      exact (checkConcreteEPH_iff _ _ _ _ _).symm
    have aux (i : Fin 2) : slot i.succ.castSucc = true := by
      fin_cases i
      · change (true && decide (obs.output.2 0 = obs.scalars 1)) = true
        simp [replies 0]
      · change (true && decide (obs.output.2 1 = obs.scalars 2)) = true
        simp [replies 1]
    have all : (List.finRange 4).all slot = (bbs && device) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true_iff]
      constructor
      · intro checked
        have each := List.all_eq_true.mp checked
        exact ⟨core ▸ each 0 (by simp), eph ▸ each (Fin.last 3) (by simp)⟩
      · intro both
        apply List.all_eq_true.mpr
        intro i _
        fin_cases i
        · exact core.symm ▸ both.1
        · exact aux 0
        · exact aux 1
        · exact eph.symm ▸ both.2
    rw [getEq, all]
    change _ = (family.paddingOutside preserveOutside n obs.output.1 &&
      family.selectedPhysicalScore (profile := profile) valid k width n trace)
    unfold selectedPhysicalScore
    change _ = (family.paddingOutside preserveOutside n obs.output.1 &&
      (match family.readRaw n obs.output.1 with
        | none => false
        | some o =>
          (decide (family.selectedPhysicalGuard (profile := profile) k width n log o) &&
            (v.scalar 0).fs.accepts ((v.scalar 0).statement o) ((v.scalar 0).proof o) (obs.scalars 0)) &&
          checkConcreteEPH msgHash base.pedersen answer o.retained.retained.2.statement o.retained.retained.2.wire))
    rw [read]
    simp only [Bool.and_assoc]
    rfl

/-- The fixed world used by the pad wallet and by the pinned verifier is
    the same world. The device and BBS replies are those of the original
    observation and the signing log is shared. -/
theorem paddedFixedScore_eq (payload : Fin 2 → ByteArray) (preserveOutside : Bool)
    (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (raw : BbsEphRawPresentation)
    (log : SigningLog) :
    let prior := fixedObservation (profile := profile) base.pedersen (family.verifier n) table shake
      (family.parsed n) raw
    let padded := fixedObservation (profile := profile) base.pedersen (family.paddedVerifier payload preserveOutside n)
      table shake (family.paddedParsed payload preserveOutside n) (raw, padAnswer table payload)
    registeredScore (profile := profile) base.pedersen (family.paddedVerifier payload preserveOutside n)
      tomGT tomHT valid k width (family.nonceBytes n) (padded, log) =
      (family.paddingOutside preserveOutside n raw &&
        family.selectedPhysicalScore (profile := profile) valid k width n (prior, log)) := by
  intro prior padded
  have observed : ∀ i : Fin 2, padded.output.2 i = padded.scalars i.succ :=
    fun i => (family.paddedFixed_other (profile := profile) payload preserveOutside n
      table shake (raw, padAnswer table payload) i).symm
  have score := family.paddedScore_eq_of_replies (profile := profile) payload preserveOutside
    valid k width n padded log observed
  obtain ⟨output, scalarZero, inner, binding, words⟩ :=
    family.paddedFixed_selected_fields (profile := profile) payload preserveOutside n table shake
      (raw, padAnswer table payload)
  have matched := family.selectedScore_same_replies (profile := profile) valid k width n
    (padded.onRead Prod.fst) prior log output scalarZero inner binding words
  exact score.trans (congrArg (fun x => family.paddingOutside preserveOutside n raw && x) matched)

theorem paddedFixedScore_readerOnly (payload : Fin 2 → ByteArray)
    (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (raw : BbsEphRawPresentation)
    (log : SigningLog) :
    let prior := fixedObservation (profile := profile) base.pedersen (family.verifier n) table shake
      (family.parsed n) raw
    let padded := fixedObservation (profile := profile) base.pedersen (family.paddedVerifier payload false n)
      table shake (family.paddedParsed payload false n) (raw, padAnswer table payload)
    registeredScore (profile := profile) base.pedersen (family.paddedVerifier payload false n)
      tomGT tomHT valid k width (family.nonceBytes n) (padded, log) =
      family.selectedPhysicalScore (profile := profile) valid k width n (prior, log) := by
  exact (family.paddedFixedScore_eq (profile := profile) payload false valid k width n table shake raw log).trans (by
    simp only [paddingOutside, Bool.false_eq_true, ite_false]
    unfold selectedPhysicalScore
    cases h : family.readRaw n raw <;>
      simp only [fixedObservation, h, Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and])

theorem paddedGenerators (payload : Fin 2 → ByteArray) (preserveOutside : Bool) (n : Nonce) :
    (family.paddedVerifier payload preserveOutside n).core.sg = base.generators :=
  family.generators n

theorem paddedDomOK (payload : Fin 2 → ByteArray) (preserveOutside : Bool) (n : Nonce) (out : PaddedPresentation) :
    let v := family.paddedVerifier payload preserveOutside n
    v.core.domain ((v.scalar 0).statement out) =
      family.issuerModel.dom (v.core.pk ((v.scalar 0).statement out)) :=
  family.domOK n out.1

theorem paddedCoreDecoded (payload : Fin 2 → ByteArray) (preserveOutside : Bool)
    (n : Nonce) (out : PaddedPresentation) :
    let v := family.paddedVerifier payload preserveOutside n
    v.core.commitments ((v.scalar 0).statement out) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement out)).coreCommitments :=
  family.coreDecoded n out.1

theorem paddedPositions (payload : Fin 2 → ByteArray) (preserveOutside : Bool)
    (n : Nonce) (out : PaddedPresentation) :
    let v := family.paddedVerifier payload preserveOutside n
    ∃ len : (v.core.committedIndexes ((v.scalar 0).statement out)).length = coreCount,
      ∀ j, (v.core.committedIndexes ((v.scalar 0).statement out))[(v.codec.request.corePosition j).val]'
        (by simpa only [len] using (v.codec.request.corePosition j).isLt) = base.layout.layout.limbsSignedIndex j := by
  let real := family.fallback n
  let issuer := real.configuredPublicKey family.bp2
  let honest := (real.configuredIssuerModel_agrees family.bp2 family.keyGen family.key family.sign).1
  exact bbsEphPreNonceVerifier_positions (I := family.issuerModel)
    (family.registration.atNonce (family.nonce n)).native family.pairing family.bp2
    (family.otherScalar n) issuer honest family.nondegenerate (family.otherPlugins n) (family.outsideChecks n)
    ((family.readRaw n out.1).getD real)

/-- The original padded score still frames exactly the message and nonce
    from the registered reader. The auxiliary replies do not enter it. -/
theorem paddedFramed (payload : Fin 2 → ByteArray) (preserveOutside : Bool)
    (valid : base.transfer.Valid) (k : K) (width : Nat) (n : Nonce)
    (trace : PaddedObs × SigningLog)
    (full : registeredScore (profile := profile) base.pedersen (family.paddedVerifier payload preserveOutside n)
      tomGT tomHT valid k width (family.nonceBytes n) trace = true) :
    ∃ s m hn, innerMessage base.pedersen (family.paddedVerifier payload preserveOutside n) trace.1.output =
      deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size := by
  unfold registeredScore innerScore nativeAccepts at full
  have gate : family.paddingOutside preserveOutside n trace.1.output.1 = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp full).1).1
  cases h : family.readRaw n trace.1.output.1 with
  | none =>
    cases preserveOutside <;>
      simp [paddingOutside, ConfiguredRawFamily.verifier, PreNonceVerifier.onRawOrReject, h] at gate
  | some out =>
    let raw := trace.1.output.1
    have read : readRegisteredBbsEphOutput base (template.atNonce (family.nonce n)) raw.envelope raw.presentation =
        some ⟨family.registration.atNonce (family.nonce n), out⟩ := by
      rw [nonceFamily_readRaw_registered family.registration (family.nonce n) raw]
      have hRaw : nonceFamily_readRaw family.registration (family.nonce n) raw = some out := h
      rw [hRaw]
      rfl
    obtain ⟨s, hn, address, nonceWidth, holderWidth⟩ := (registeredBbsEph_signingFrame read rfl).2.2
    refine ⟨s, family.nonceBytes n, hn, ?_, nonceWidth, holderWidth⟩
    change (signingTarget (bbsEphDevicePort (family.registration.atNonce (family.nonce n)).native)
      ((family.readRaw n raw).getD (family.fallback n))).message = _
    rw [h]
    exact address


section EnrolledSelected

variable {State : Type} [SampleableType Nonce]

/-- The selected BBS/device event on the original lazy-SHA registration
    run is bounded by the pinned six games. Only the reductions use a wallet
    that carries two additional scalar replies, at six SHA charges. -/
theorem selected_lazy_bound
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
    let selected := fun k n => family.selectedPhysicalScore (profile := profile) valid k width n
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
    let actual := enrolledScoreProgram (profile := profile) base.pedersen family.verifier family.parsed selected
      secret outsideShake signedIndex enrollment.issuedLimbs pre wallet []
    let e := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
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
  intro signedIndex width padded paddedTail selected
  exact selected_enrolled_authentication (profile := profile) base.pedersen family.verifier padded payload
    family.parsed selected paddedTail family.nonceBytes
    (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
    tomGT tomHT valid width secret nonzero outsideShake enrollment signedIndex pre wallet fallbackMessage
    qH qG s signBudget shaBudget shakeBudget ht hx T U hb V base.generators (family.paddedGenerators payload false)
    (fun n o _ => family.paddedDomOK payload false n o)
    (fun n o _ => family.paddedCoreDecoded payload false n o)
    (fun _ n o _ _ => family.paddedPositions payload false n o)
    (fun k n => family.paddedFramed (profile := profile) payload false valid k width n)
    (fun k n => family.paddedFixedScore_readerOnly (profile := profile) payload valid k width n)

end EnrolledSelected

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.paddedFixedScore_eq
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.paddedFixedScore_readerOnly
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.paddedFramed
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.selected_lazy_bound

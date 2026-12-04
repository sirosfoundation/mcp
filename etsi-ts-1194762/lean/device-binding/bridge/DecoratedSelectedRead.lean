-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedDisclosurePort

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 120000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

/-- The wallet supplies only the presentation. The disclosure decorator
    attaches the actual mapped rows. Envelope construction is independent. -/
abbrev DecoratedWire := ByteArray × List (List Nat)
abbrev DecoratedEnvelope := DecoratedWire → Option Octets

/-- Attach the independently reconstructed envelope to the untouched
    raw presentation and the public mapped scalar rows. -/
def supplyEnvelope (envelope : DecoratedEnvelope) (raw : DecoratedWire) : DecoratedRawPresentation :=
  (⟨(envelope raw).getD [], raw.1⟩, raw.2)

noncomputable def decoratedWireVerifier (envelope : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce) :
    PreNonceVerifier BlsG1 TomPoint DecoratedWire limbs coreCount L base.transfer
      family.issuerModel base.pedersen :=
  let v := (family.decoratedVerifier positions n).onRaw (supplyEnvelope envelope)
  { v with ok := fun raw => (envelope raw).isSome && v.ok raw }

noncomputable def decoratedWireParsed (envelope : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce) :
    ParsedBindingTail base.pedersen (family.decoratedWireVerifier envelope positions n) where
  tail := (family.decoratedParsed positions n).tail ∘ supplyEnvelope envelope
  sameBytes raw := (family.decoratedParsed positions n).sameBytes (supplyEnvelope envelope raw)

theorem decoratedWireDomOK (envelope : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce)
    (raw : DecoratedWire) :
    let v := family.decoratedWireVerifier envelope positions n
    v.core.domain ((v.scalar 0).statement raw) = family.issuerModel.dom (v.core.pk ((v.scalar 0).statement raw)) :=
  family.decoratedDomOK positions n (supplyEnvelope envelope raw)

theorem decoratedWireCoreDecoded (envelope : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce)
    (raw : DecoratedWire) :
    let v := family.decoratedWireVerifier envelope positions n
    v.core.commitments ((v.scalar 0).statement raw) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement raw)).coreCommitments :=
  family.decoratedCoreDecoded positions n (supplyEnvelope envelope raw)

theorem decoratedWirePositions (envelope : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce)
    (raw : DecoratedWire) :
    let v := family.decoratedWireVerifier envelope positions n
    ∃ len : (v.core.committedIndexes ((v.scalar 0).statement raw)).length = coreCount,
      ∀ j, (v.core.committedIndexes ((v.scalar 0).statement raw))[(v.codec.request.corePosition j).val]'
        (by simpa only [len] using (v.codec.request.corePosition j).isLt) = base.layout.layout.limbsSignedIndex j :=
  family.decoratedPositions positions n (supplyEnvelope envelope raw)

theorem decoratedWireFramed (envelope : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce)
    (raw : DecoratedWire) :
    ∃ s m hn, innerMessage base.pedersen (family.decoratedWireVerifier envelope positions n) raw =
      deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size :=
  family.decoratedFramed positions n (supplyEnvelope envelope raw)

local notation "WireObs" => InnerDigestNative.Observation DecoratedWire limbs base.transfer.reps
local notation "WireVerifier" =>
  PreNonceVerifier BlsG1 TomPoint DecoratedWire limbs coreCount L base.transfer family.issuerModel base.pedersen
local notation "PaddedWire" => DecoratedWire × (Fin 2 → Nat)
local notation "PaddedWireObs" => InnerDigestNative.Observation PaddedWire limbs base.transfer.reps
local notation "PaddedWireVerifier" =>
  PreNonceVerifier BlsG1 TomPoint PaddedWire limbs coreCount L base.transfer family.issuerModel base.pedersen

private def wirePaddingPort (payload : ByteArray) (i : Fin 2) : ScalarVerifierPort PaddedWire where
  Stmt := Unit
  Proof := Nat
  Commit := Unit
  fs := ⟨fun _ _ => true, fun _ _ => (), fun _ c => c⟩
  statement _ := ()
  proof output := output.2 i
  payload _ _ := payload
  payload_inj := by rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ _; exact ⟨rfl, rfl⟩

private def wirePaddingMeaning : Meaning BLSScalar BlsG1 Unit where
  commits _ := []
  iss _ _ := True
  Wit := Unit
  rel _ _ _ := True
  Brk := Empty
  breaks _ bad := nomatch bad

private def wirePaddingPlugin (payload : ByteArray) (i : Fin 2) (pg : PedGens BlsG1) :
    ScalarPluginPort (wirePaddingPort payload i) pg where
  meaning := wirePaddingMeaning
  extract _ _ _ := .inl ([], ())
  sound _ _ _ _ := ⟨List.Forall₂.nil, fun _ => trivial⟩
  wire _ := []

/-- Pad the two unselected scalar slots with the replies from the actual
    padding continuation. The typed selected ports are unchanged. -/
def padDecoratedWire (payload : Fin 2 → ByteArray) (v : WireVerifier) : PaddedWireVerifier :=
  let pulled := v.onRaw (Prod.fst : PaddedWire → DecoratedWire)
  let ports : Fin 3 → ScalarVerifierPort PaddedWire :=
    Fin.cases (pulled.scalar 0) (fun i => wirePaddingPort (payload i) i)
  { codec := pulled.codec
    device := pulled.device
    scalar := ports
    core := by simpa only [ports, Fin.cases_zero] using pulled.core
    plugins := fun i => by simpa only [ports, Fin.cases_succ] using wirePaddingPlugin (payload i) i base.pedersen
    ok := pulled.ok }

def padDecoratedWireParsed (payload : Fin 2 → ByteArray) {v : WireVerifier}
    (parsed : ParsedBindingTail base.pedersen v) :
    ParsedBindingTail base.pedersen (family.padDecoratedWire payload v) where
  tail output := parsed.tail output.1
  sameBytes output := parsed.sameBytes output.1

/-- The selected device answer from the original registered observation. -/
noncomputable def wireDeviceAnswer (valid : base.transfer.Valid) (obs : WireObs) :
    DeviceAnswer profile limbs base.transfer.reps base.transfer.bc :=
  let project := Signing.rawDeviceTupleEquiv profile limbs base.transfer.reps base.transfer.bc
    (valid.challengeMax.trans (by decide))
  (project (obs.binding, obs.words)).1

/-- The nonce, registered issuer, selected BBS proof and EPH proof after
    observing the actual per-output disclosure values. -/
noncomputable def decoratedWireChecks (v : WireVerifier) (valid : base.transfer.Valid)
    (width : Nat) (nonce : ByteArray) (pk : family.issuerModel.PK) (obs : WireObs) (log : SigningLog) : Bool := by
  classical
  exact
    (v.ok obs.output &&
      @decide ((DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement obs.output)).nonce = nonce ∧
        DeviceRegistrationMatches width limbs v.codec.request.params profile base.transfer ∧
        Signing.MessageFresh log (innerMessage base.pedersen v obs.output) ∧ v.core.pk ((v.scalar 0).statement obs.output) = pk)
          (Classical.propDecidable _)) &&
    (nativeCheckAt (profile := profile) v.codec v.scalar v.device p256_order_annihilates
      (fun _ => InnerDigestSigning.p256Representative obs.inner) base.pedersen tomGT tomHT 0 obs.output
        (.inl (obs.scalars 0)) &&
    nativeCheckAt (profile := profile) v.codec v.scalar v.device p256_order_annihilates
      (fun _ => InnerDigestSigning.p256Representative obs.inner) base.pedersen tomGT tomHT (Fin.last 3) obs.output
        (.inr (wireDeviceAnswer (profile := profile) valid obs)))

omit [DecidableEq PairingTarget] in
/-- The padded score is exactly the selected score when its two auxiliary
    scalar replies equal the replies carried by the padded wallet. -/
theorem decoratedScore_eq_of_replies (v : WireVerifier) (payload : Fin 2 → ByteArray)
    (valid : base.transfer.Valid) (width : Nat) (nonce : ByteArray) (k : K)
    (obs : PaddedWireObs) (log : SigningLog) (replies : ∀ i : Fin 2, obs.output.2 i = obs.scalars i.succ) :
    registeredScore (profile := profile) base.pedersen (family.padDecoratedWire payload v)
      tomGT tomHT valid k width nonce (obs, log) =
    family.decoratedWireChecks (profile := profile) v valid width nonce (family.issuerModel.pk k)
      (obs.onRead Prod.fst) log := by
  classical
  let pv := family.padDecoratedWire payload v
  let view := obs.onRead Prod.fst
  let answer := wireDeviceAnswer (profile := profile) valid view
  let messageHash := fun _ : ByteArray => InnerDigestSigning.p256Representative obs.inner
  let next : Fin 4 → Nat ⊕ DeviceAnswer profile limbs base.transfer.reps base.transfer.bc :=
    Fin.lastCases (.inr answer) (fun i => .inl (obs.scalars i))
  let check i := nativeCheckAt (profile := profile) pv.codec pv.scalar pv.device p256_order_annihilates
    messageHash base.pedersen tomGT tomHT i obs.output (next i)
  let bbs := nativeCheckAt (profile := profile) v.codec v.scalar v.device p256_order_annihilates
    messageHash base.pedersen tomGT tomHT 0 view.output (.inl (view.scalars 0))
  let eph := nativeCheckAt (profile := profile) v.codec v.scalar v.device p256_order_annihilates
    messageHash base.pedersen tomGT tomHT (Fin.last 3) view.output (.inr answer)
  have core : check 0 = bbs := rfl
  have device : check (Fin.last 3) = eph := rfl
  have aux (i : Fin 2) : check i.succ.castSucc = true := by
    fin_cases i
    · change (true && decide (obs.output.2 0 = obs.scalars 1)) = true
      simp [replies 0]
    · change (true && decide (obs.output.2 1 = obs.scalars 2)) = true
      simp [replies 1]
  have all : (List.finRange 4).all check = (bbs && eph) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true_iff]
    constructor
    · intro checked
      have each := List.all_eq_true.mp checked
      exact ⟨core ▸ each 0 (by simp), device ▸ each (Fin.last 3) (by simp)⟩
    · intro both
      apply List.all_eq_true.mpr
      intro i _
      fin_cases i
      · exact core.symm ▸ both.1
      · exact aux 0
      · exact aux 1
      · exact device.symm ▸ both.2
  unfold registeredScore innerScore nativeAccepts decoratedWireChecks
  change (_ && (List.finRange 4).all check) = (_ && (bbs && eph))
  rw [all]
  rfl

omit [DecidableEq PairingTarget] in
private theorem decoratedWireChecks_same (v : WireVerifier) (valid : base.transfer.Valid)
    (width : Nat) (nonce : ByteArray) (pk : family.issuerModel.PK) (a b : WireObs) (log : SigningLog)
    (out : a.output = b.output) (scalar : a.scalars 0 = b.scalars 0)
    (inner : a.inner = b.inner) (binding : a.binding = b.binding) (words : a.words = b.words) :
    family.decoratedWireChecks (profile := profile) v valid width nonce pk a log =
      family.decoratedWireChecks (profile := profile) v valid width nonce pk b log := by
  unfold decoratedWireChecks wireDeviceAnswer
  rw [out, scalar, inner, binding, words]


omit [DecidableEq PairingTarget] in
private theorem decoratedAuxiliaryAddress (v : WireVerifier) (payload : Fin 2 → ByteArray)
    (out : PaddedWire) (i : Fin 2) :
    registeredScalarAddress base.pedersen (family.padDecoratedWire payload v) i.succ out =
      (mixedScalarDST i.succ, payload i) := by
  fin_cases i <;> rfl

omit [DecidableEq PairingTarget] in
private theorem decoratedAuxiliaryReply (v : WireVerifier) (parsed : ParsedBindingTail base.pedersen v)
    (payload : Fin 2 → ByteArray) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (out : DecoratedWire) (i : Fin 2) :
    (fixedObservation (profile := profile) base.pedersen (family.padDecoratedWire payload v) table shake
      (family.padDecoratedWireParsed payload parsed) (out, padAnswer table payload)).scalars i.succ =
        padAnswer table payload i := by
  let addr := registeredScalarAddress base.pedersen (family.padDecoratedWire payload v) i.succ
    (out, padAnswer table payload)
  change bbsScalarView (toFieldWord (fixedExpand table addr.2 addr.1)) = _
  simp only [addr, family.decoratedAuxiliaryAddress, padAnswer]

omit [DecidableEq PairingTarget] in
private theorem decoratedObserver_fields (v : WireVerifier) (parsed : ParsedBindingTail base.pedersen v)
    (payload : Fin 2 → ByteArray) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (out : PaddedWire) :
    let original := fixedObservation (profile := profile) base.pedersen v table shake parsed out.1
    let padded := fixedObservation (profile := profile) base.pedersen (family.padDecoratedWire payload v) table shake
      (family.padDecoratedWireParsed payload parsed) out
    padded.output.1 = original.output ∧ padded.scalars 0 = original.scalars 0 ∧ padded.inner = original.inner ∧
      padded.binding = original.binding ∧ padded.words = original.words :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq PairingTarget] in
theorem decoratedFixedScore (v : WireVerifier) (parsed : ParsedBindingTail base.pedersen v)
    (payload : Fin 2 → ByteArray) (valid : base.transfer.Valid) (width : Nat) (nonce : ByteArray) (k : K)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (out : DecoratedWire)
    (log : SigningLog) :
    let original := fixedObservation (profile := profile) base.pedersen v table shake parsed out
    let padded := fixedObservation (profile := profile) base.pedersen (family.padDecoratedWire payload v) table shake
      (family.padDecoratedWireParsed payload parsed) (out, padAnswer table payload)
    registeredScore (profile := profile) base.pedersen (family.padDecoratedWire payload v)
      tomGT tomHT valid k width nonce (padded, log) =
    family.decoratedWireChecks (profile := profile) v valid width nonce (family.issuerModel.pk k) original log := by
  intro original padded
  have replies (i : Fin 2) : padded.output.2 i = padded.scalars i.succ :=
    (family.decoratedAuxiliaryReply (profile := profile) v parsed payload table shake out i).symm
  have score := family.decoratedScore_eq_of_replies (profile := profile) v payload valid width nonce k padded log replies
  obtain ⟨output, scalar, inner, binding, words⟩ :=
    family.decoratedObserver_fields (profile := profile) v parsed payload table shake (out, padAnswer table payload)
  exact score.trans (family.decoratedWireChecks_same (profile := profile) v valid width nonce (family.issuerModel.pk k)
    (padded.onRead Prod.fst) original log output scalar inner binding words)


/-- Parse and verify the actual decorated presentation on read-only public
    SHA and SHAKE. The verifier returns the native retained target.
    Physical freshness is checked by the surrounding signing game. -/
noncomputable def concreteDecoratedWireRead (envelope : DecoratedEnvelope) (positions : DisclosurePositions)
    (valid : base.transfer.Valid) (width : Nat) (pk : family.issuerModel.PK) (n : Nonce) (raw : DecoratedWire) :
    OracleComp VerifierReads (Option ByteArray) := do
  let v := family.decoratedWireVerifier envelope positions n
  let obs ← registeredVerifierReads (profile := profile) base.pedersen v (family.decoratedWireParsed envelope positions n) raw
  pure (obs.bind fun o =>
    if family.decoratedWireChecks (profile := profile) v valid width (family.nonceBytes n) pk o [] then
      some (innerMessage base.pedersen v raw)
    else none)

/-- Exact selected read result on the supplied public table and original raw
    bytes. Any successful result is its retained signing message. -/
theorem concreteDecoratedWireRead_eval (envelope : DecoratedEnvelope) (positions : DisclosurePositions)
    (valid : base.transfer.Valid) (width : Nat) (pk : family.issuerModel.PK) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : DecoratedWire) :
    let v := family.decoratedWireVerifier envelope positions n
    let obs := fixedObservation (profile := profile) base.pedersen v table sh (family.decoratedWireParsed envelope positions n) raw
    evalVerifierReads table sh (family.concreteDecoratedWireRead (profile := profile) envelope positions
      valid width pk n raw) =
      if family.decoratedWireChecks (profile := profile) v valid width (family.nonceBytes n) pk obs [] then
        some (innerMessage base.pedersen v raw)
      else none := by
  intro v obs
  let program := registeredVerifierReads (profile := profile) base.pedersen v (family.decoratedWireParsed envelope positions n) raw
  have observed : evalVerifierReads table sh program = some obs :=
    registeredVerifierReads_eval (profile := profile) base.pedersen v (family.decoratedWireParsed envelope positions n) raw table sh
  change evalVerifierReads table sh (program >>= fun result =>
    pure (result.bind fun o =>
      if family.decoratedWireChecks (profile := profile) v valid width (family.nonceBytes n) pk o [] then
        some (innerMessage base.pedersen v raw)
      else none)) = _
  simp only [evalVerifierReads, simulateQ_bind, simulateQ_pure] at observed ⊢
  rw [observed]
  rfl

set_option maxHeartbeats 1500000 in
theorem concreteDecoratedWireRead_sound (envelope : DecoratedEnvelope) (positions : DisclosurePositions)
    (valid : base.transfer.Valid) (width : Nat) (k : K) (n : Nonce)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : DecoratedWire)
    (log : SigningLog) (message : ByteArray)
    (accept : evalVerifierReads table sh (family.concreteDecoratedWireRead (profile := profile) envelope positions
      valid width (family.issuerModel.pk k) n raw) = some message)
    (fresh : Signing.MessageFresh log message) :
    let v := family.decoratedWireVerifier envelope positions n
    let obs := fixedObservation (profile := profile) base.pedersen v table sh (family.decoratedWireParsed envelope positions n) raw
    family.decoratedWireChecks (profile := profile) v valid width (family.nonceBytes n) (family.issuerModel.pk k) obs log = true := by
  intro v obs
  have read_eq := family.concreteDecoratedWireRead_eval (profile := profile) envelope positions
    valid width (family.issuerModel.pk k) n table sh raw
  rw [read_eq] at accept
  split at accept
  next publicChecked =>
    have target := Option.some.inj accept
    rw [← target] at fresh
    change Signing.MessageFresh log (innerMessage base.pedersen v obs.output) at fresh
    simp only [decoratedWireChecks, Bool.and_eq_true, decide_eq_true_eq] at publicChecked ⊢
    exact ⟨⟨publicChecked.1.1, ⟨publicChecked.1.2.1, publicChecked.1.2.2.1, fresh,
      publicChecked.1.2.2.2.2⟩⟩, publicChecked.2⟩
  next => contradiction

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.decoratedFixedScore
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.concreteDecoratedWireRead_eval
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.concreteDecoratedWireRead_sound

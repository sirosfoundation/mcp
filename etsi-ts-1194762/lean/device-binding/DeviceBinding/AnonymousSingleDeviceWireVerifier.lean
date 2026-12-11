-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousTwoEnrollmentTrace
import DeviceBinding.AcceptedConcreteDeviceCheck
import DeviceBinding.FullEnvelopeFraming
import DeviceBinding.RegisteredVerifierReads

namespace DeviceBinding.AnonymousEnrollment

open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket AcceptedTranscript CanonicalFourSlot
open SharedShaReplay.AuxiliaryCommon

variable {limbs coreCount L width : Nat}

/-- Read the domain and BBS challenge as actual XMD calls, the signing
digest at the retained wire message, and the device reply at its binding
address, all through the same public ports. -/
def singleDevicePublicInputs {base : BbsEphRequest limbs coreCount L}
    (profile : Profile) (bits : base.transfer.bc ≤ 384) (output : BbsEphOutput base) :
    OracleComp VerifierReads (Option (Nat × Nat × BindingDigest × DeviceAnswer profile limbs base.transfer.reps base.transfer.bc)) :=
  verifierClient (do
    let credential := output.retained.selected.credential
    let domain ← SharedShaReplay.scalar (bytes bbsDomainDst,
      bytes (bbsDomainPayload credential.issuerPk credential.header base.generators))
    let c ← SharedShaReplay.scalar (bytes bbsChallengeDst, bytes output.bbs.challengePayload)
    let device := output.retained.retained.2
    let inner ← SharedShaReplay.sha device.statement.val
    let reply ← readDeviceAnswer profile limbs base.transfer.reps base.transfer.bc bits
      (device.statement.val, device.wire.first.val)
    pure (domain, c, inner, reply))

/-- The verifier's four public results are the exact projections of one
fixed SHA/SHAKE assignment at the original registered byte addresses. -/
theorem singleDevicePublicInputs_eval {base : BbsEphRequest limbs coreCount L}
    (profile : Profile) (bits : base.transfer.bc ≤ 384) (output : BbsEphOutput base)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    let credential := output.retained.selected.credential
    let device := output.retained.retained.2
    evalVerifierReads table shake (singleDevicePublicInputs profile bits output) = some
      (bbsScalarView (toFieldWord (fixedExpand table
          (bytes (bbsDomainPayload credential.issuerPk credential.header base.generators)) (bytes bbsDomainDst))),
        bbsScalarView (toFieldWord (fixedExpand table (bytes output.bbs.challengePayload) (bytes bbsChallengeDst))),
        table device.statement.val,
        fixedDeviceAnswer table shake profile limbs base.transfer.reps base.transfer.bc bits
          (device.statement.val, device.wire.first.val)) := by
  intro credential device
  rw [singleDevicePublicInputs, verifierClient_fixed]
  have reply := readDeviceAnswer_fixed table shake profile limbs base.transfer.reps base.transfer.bc bits
    (device.statement.val, device.wire.first.val)
  simp only [fixedClient] at reply
  simp only [fixedClient, simulateQ_bind, scalar, SharedShaReplay.sha, simulateQ_spec_query, fixedClientImpl,
    pure_bind, reply, simulateQ_pure, credential, device]
  rfl

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

/-- The source for a registered layout with one credential and one EPH
plugin. The only selected entry is the checked Annex plugin entry. The BBS
and EPH equations are checked on that same wire before returning its envelope. -/
noncomputable def verifySingleDeviceWire (base : BbsEphRequest limbs coreCount L) (width : Nat)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (profile : Profile) (request : AnnexPresentationRequest) (nonce : ByteArray)
    (envelope : Octets) (wire : ByteArray) : OracleComp VerifierReads (Option Octets) := by
  classical
  exact do
    if h : request.credentials.length = 1 ∧ request.plugins.length = 1 ∧ request.nonce = nonce ∧
        DeviceRegistrationMatches width limbs base.layout.params profile base.transfer then
      match readRegisteredBbsEphOutput base request envelope wire with
      | none => pure none
      | some ⟨registration, output⟩ =>
        let bits : registration.native.transfer.bc ≤ 384 :=
          h.2.2.2.2.2.2.1.challengeMax.trans (by decide : 128 ≤ 384)
        match ← singleDevicePublicInputs (base := registration.native) profile bits output with
        | none => pure none
        | some (domain, c, inner, reply) =>
          let bbsHash : BbsHashToScalar := fun dst payload =>
            if dst = bbsChallengeDst ∧ payload = output.bbs.challengePayload then some (c : BLSScalar) else none
          let device := output.retained.retained.2
          let e := checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative inner)
            base.pedersen reply device.statement device.wire
          pure (if (domain : BLSScalar) = output.bbs.statement.domain ∧
            checkBbsVerifierInput pairing bp2 bbsHash output.bbs = true ∧ e = true then some envelope else none)
    else pure none

/-- Acceptance for one registered wire when the raw replies satisfy the
original BBS and EPH checks. The public-input premise uses the actual
verifier computation, so repeated addresses share a single word. -/
theorem verifySingleDeviceWire_eval_of_checks (base : BbsEphRequest limbs coreCount L) (width : Nat)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (profile : Profile) (request : AnnexPresentationRequest) (nonce : ByteArray)
    (envelope : Octets) (wire : ByteArray) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (shape : request.credentials.length = 1 ∧ request.plugins.length = 1 ∧ request.nonce = nonce)
    (mode : DeviceRegistrationMatches width limbs base.layout.params profile base.transfer)
    (registration : AnnexRequestRegistration base request) (output : BbsEphOutput registration.native)
    (selected : readRegisteredBbsEphOutput base request envelope wire = some ⟨registration, output⟩)
    (domain c : Nat) (inner : BindingDigest) (reply : DeviceAnswer profile limbs base.transfer.reps base.transfer.bc)
    (publicReads : evalVerifierReads sha shake (singleDevicePublicInputs (base := registration.native) profile
      (mode.2.2.2.1.challengeMax.trans (by decide : 128 ≤ 384)) output) = some (domain, c, inner, reply))
    (domainMatches : (domain : BLSScalar) = output.bbs.statement.domain)
    (challengeMatches : (c : BLSScalar) = output.bbs.proof.c)
    (bbs : (Agm.Bbs.fs ⟨pairing, bp2, output.bbs.issuer⟩).checks output.bbs.statement output.bbs.proof = true)
    (eph : let device := output.retained.retained.2
      checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative inner)
        base.pedersen reply device.statement device.wire = true) :
    evalVerifierReads sha shake (verifySingleDeviceWire base width pairing bp2 profile request nonce envelope wire) =
      some envelope := by
  classical
  unfold verifySingleDeviceWire
  rw [dite_eq_left ⟨shape.1, shape.2.1, shape.2.2, mode⟩, selected]
  unfold evalVerifierReads at publicReads ⊢
  rw [simulateQ_bind, publicReads]
  have acceptedBbs : checkBbsVerifierInput pairing bp2
      (fun dst payload => if dst = bbsChallengeDst ∧ payload = output.bbs.challengePayload then
        some (c : BLSScalar) else none) output.bbs = true :=
    (checkBbsVerifierInput_iff ..).mpr ⟨bbs, by simp [challengeMatches]⟩
  change (if (domain : BLSScalar) = output.bbs.statement.domain ∧ _ = true ∧ _ = true then
    some envelope else none) = some envelope
  simp [domainMatches, acceptedBbs]
  exact eph

/-- Reconstruct the public envelope from the original BBS proof, the configured
disclosure map, and the request's registered scope and commitment positions. -/
def singleDeviceEnvelope (base : BbsEphRequest limbs coreCount L) (wire : ByteArray) : Option Octets := do
  let config : FullEnvelopeCredentialConfig := ⟨L, base.scope.issuerKey, base.scope.issuerSchema,
    base.scope.disclosureIndexes.map Fin.val, (List.ofFn base.layout.layout.indexes).map Fin.val⟩
  let parsed ← fullEnvelopePresentation [config] base.scope.pluginIds wire
  let credential ← parsed.credentials[0]?
  let mapped ← (base.scope.disclosureIndexes.zip credential.disclosed).mapM fun (index, word) =>
    ZMod.val <$> base.disclosures index word
  buildFullEnvelope base.scope.context [config] base.scope.pluginIds wire [mapped]

/-- The selector-free original reader for one registered BBS+EPH wire. -/
noncomputable def singleDeviceMode1Reader {PK : Type} (base : BbsEphRequest limbs coreCount L) (width : Nat)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (req : Profile → PK → ByteArray → AnnexPresentationRequest) : Mode1Reader PK ByteArray BlsG1 L limbs :=
  registeredMode1Reader base req fun profile pk nonce wire =>
    match singleDeviceEnvelope base wire with
    | none => pure none
    | some env => verifySingleDeviceWire base width pairing bp2 profile (req profile pk nonce) nonce env wire

theorem singleDeviceMode1Reader_eval {PK : Type} (base : BbsEphRequest limbs coreCount L) (width : Nat)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (req : Profile → PK → ByteArray → AnnexPresentationRequest)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (profile : Profile) (pk : PK) (nonce wire : ByteArray) (envelope : Octets)
    (registration : AnnexRequestRegistration base (req profile pk nonce))
    (selected : BbsEphOutput registration.native)
    (rebuilt : singleDeviceEnvelope base wire = some envelope)
    (verified : evalVerifierReads sha shake
      (verifySingleDeviceWire base width pairing bp2 profile (req profile pk nonce) nonce envelope wire) = some envelope)
    (parsed : readRegisteredBbsEphOutput base (req profile pk nonce) envelope wire = some ⟨registration, selected⟩) :
    evalVerifierReads sha shake (singleDeviceMode1Reader base width pairing bp2 req profile pk nonce wire) =
      some (canonicalAcceptedView (bbsEphDevicePort registration.native) selected selected.bbs.statement.domain
        (registration.native.layout.layout.indexes ∘ registration.native.layout.layout.position)) := by
  unfold singleDeviceMode1Reader
  refine registeredMode1Reader_eval_of_source base req _ sha shake profile pk nonce wire envelope
    registration selected ?_ parsed
  simpa only [rebuilt] using verified

variable {Nonce : Type} [SampleableType Nonce]

/-- A precomputed honest wire can be submitted after both credential calls
return. Given an accepting public-hash trace for this wire and the sampled
request, the original one-plugin game accepts with positive probability. -/
theorem twoEnrollmentAccepted_singleDeviceWire (base : BbsEphRequest limbs coreCount L)
    (I : Issuer BLSScalar BlsG1 L) (schema : Schema L width limbs) (other : Fin 2 → Fin L → BLSScalar)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (req : Profile → I.PK → ByteArray → AnnexPresentationRequest) (encode : Nonce → ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    {keys : Fin 2 → EnrollmentSecret}
    (registry : Registry 2 0)
    (registered : register (honestPublicKey ∘ keys) Fin.elim0 = some registry)
    (key : I.K) (issuerKey : key ∈ support I.keyGen)
    (sigAlice sigBob : BlsG1 × BLSScalar)
    (alice : I.sign key (enrolledMessages schema (registry.publicKey (.inl 0)) (other 0)) = some sigAlice)
    (bob : I.sign key (enrolledMessages schema (registry.publicKey (.inl 1)) (other 1)) = some sigBob)
    (nonce : Nonce) (sampled : nonce ∈ support ($ᵗ Nonce)) (wire : ByteArray) (envelope : Octets)
    (registration : AnnexRequestRegistration base (req .sharedBit (I.pk key) (encode nonce)))
    (selected : BbsEphOutput registration.native)
    (rebuilt : singleDeviceEnvelope base wire = some envelope)
    (verified : evalVerifierReads sha shake
      (verifySingleDeviceWire base width pairing bp2 .sharedBit (req .sharedBit (I.pk key) (encode nonce))
        (encode nonce) envelope wire) = some envelope)
    (parsed : readRegisteredBbsEphOutput base (req .sharedBit (I.pk key) (encode nonce)) envelope wire =
      some ⟨registration, selected⟩) :
    let read := fun profile pk n wire => singleDeviceMode1Reader base width pairing bp2 req profile pk (encode n) wire
    let wallet := fun (creds : Option (BlsG1 × BLSScalar) × Option (BlsG1 × BLSScalar)) (_ : Nonce) =>
      (pure (if creds.1.isSome && creds.2.isSome then wire else ByteArray.empty) : OracleComp (WalletClient 2) ByteArray)
    0 < Pr{let result ← (runOriginal I schema .sharedBit read (fun _ => pure Fin.elim0)
      (fun _ => issueBoth schema other) wallet)}[TwoEnrollmentAccepted result] := by
  intro read wallet
  exact twoEnrollmentAccepted_of_fixedRead I schema other .sharedBit read wallet sha shake registry registered
    key issuerKey sigAlice sigBob alice bob nonce sampled wire (fun _ => [])
    (by simp [wallet, runWallet, StateT.run_pure, fixedPublic, fixedMixedShake]) _
    (singleDeviceMode1Reader_eval base width pairing bp2 req sha shake .sharedBit (I.pk key) (encode nonce) wire
      envelope registration selected rebuilt verified parsed)

end DeviceBinding.AnonymousEnrollment

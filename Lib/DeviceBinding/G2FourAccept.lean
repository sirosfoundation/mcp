-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2HolderEvidence
import DeviceBinding.G2DeviceContext
import DeviceBinding.G2WireAcceptance

/-! # The registered four-entry wallet returns octets the original verifier accepts -/

open OracleComp OracleSpec Socket Star

namespace DeviceBinding.AcceptedTranscript.G2

open G9 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

variable {L N U k : Nat} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k TomPoint cfg)

local notation "C" => h.deviceContext
local notation "Count" => (h.deviceContext.stmt.commitments.length)
local notation "DateCfg" => h.dateCfg
local notation "PmCfg" => h.pseudonymCfg
local notation "core" => h.issued.core
local notation "D" => (h.issued.core.points h.request.pedersen)
local notation "Answer" => MixedChallenge Profile.sharedBit Count cfg.reps cfg.bc

/-- Fix the transfer configuration used by both the wallet and the registered verifier. -/
def holderVerifierBase {limbs N L : Nat} (cfg : TransferConfig) (base : BbsEphRequest limbs N L) :
    BbsEphRequest limbs N L :=
  { base with transfer := cfg }

theorem holderVerifierBase_eq {limbs N L : Nat} {cfg : TransferConfig} (base : BbsEphRequest limbs N L)
    (same : base.transfer = cfg) : holderVerifierBase cfg base = base := by
  subst cfg
  cases base
  rfl

variable {base : BbsEphRequest h.deviceContext.stmt.commitments.length N L}
local notation "registered" => holderVerifierBase cfg base
variable (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
variable (bp2 : BlsG2) (digest : ByteArray → BindingDigest)

/-- Correspondence of the typed holder configuration with the registered request and encoding.
    The shared device context uses the same commitment vector, generators, and message framing. -/
structure HolderRegistration : Prop where
  schema : NamesSchema ctx.request base.scope.issuerSchema digest
  request : h.request = (atNonce registered ctx.request.nonce).bbsPortRequest
  disclosures : h.issued.disclosed = fun i => (ctx.disclosed.find? (fun entry => entry.1 == i)).map Prod.snd
  hiddenCount : U = L - ctx.disclosedBytes.length
  disclosedWidth : ctx.disclosedBytes.length ≤ L
  pairingBase : bp2 = h.bbsStatement.bp₂
  issuer : base.issuer = h.bbsStatement.pk
  generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
      (fun point => point != 0 && point != base.generators.P1)) = true ∧
    (base.generators.Q1 :: List.ofFn base.generators.H).Nodup
  domainRead : base.hashToScalar bbsDomainDst
    (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
      some h.issued.domain
  nonce : h.nonce = ctx.nonce
  envelopeDigest : h.digest = digest (bytes (ctx.envelope D))
  deviceCodec : h.deviceCodec = registeredDevicePointEncoding
  deviceY0 : (C).Y0 = base.pedersen.Y0
  deviceY1 : (C).Y1 = base.pedersen.Y1
  deviceGT : (C).GT = tomGT
  deviceHT : (C).HT = tomHT
  deviceGTNonzero : (C).GT ≠ 0
  limbBits : cfg.bx = (C).stmt.limbBits
  allowedWidth : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128
  validTransfer : cfg.Valid
  deviceCount : Count = 2 * ((256 + cfg.bx - 1) / cfg.bx)
  deviceCommitments : (C).stmt.commitments = List.ofFn (D ∘ base.layout.layout.position)
  deviceMessage : ∀ T salt, frameDeviceMessage (ctx.deviceMessageFields D T salt) = some ((C).message T salt)

/-- Size limits of the registered public frame and its component words. -/
def HolderWireBounds : Prop :=
  ∀ (words : BbsProofWords (L - ctx.disclosedBytes.length) N)
    (challenge : BLSScalar) (digits : Fin (DateCfg).digitCount → BlsG1 × BLSScalar × BLSScalar × BLSScalar)
    (nym : BlsG1) (pmProof : Pseudonym.Proof BLSScalar k) (eph : EPHProofFrame Count cfg.reps),
    words.commitments = D → words.Canonical → eph.Fits cfg →
    RegisteredFrameBounds ctx words (frameDateRangeProof challenge digits)
      (framePolynomialPseudonymProof nym pmProof) (octets (eph.encode cfg))

/-- The actual returned local proofs are serialized, using the original credential's registered
    disclosure and plugin order. -/
def frameHolderOutput (out : h.Output) : Option (Octets × ByteArray) := do
  let (bbs, range, pseudonym, device) := out
  let eph ← frameDeviceView cfg device
  if width : range.digits.length = (DateCfg).digitCount then
    let words : BbsProofWords (L - ctx.disclosedBytes.length) N := packBbs (L - ctx.disclosedBytes.length) bbs.1 bbs.2
    let dateWords := frameDateRangeProof range.c (dateDigitsOf range width)
    let pmWords := framePolynomialPseudonymProof h.pseudonymStatement.nym pseudonym
    let ephWords := octets (eph.encode cfg)
    some (ctx.envelope words.commitments, ctx.presentation words dateWords pmWords ephWords)
  else none

/-- Run the typed holder and return the original verifier's envelope and presentation octets. -/
noncomputable def registeredFourEntryWallet : ScalarRun h.DeviceReply (Option (Octets × ByteArray)) :=
  fun cache => (fun result => (result.1.bind (frameHolderOutput h ctx), result.2)) <$>
    (fourEntryHolder h).run cache

private theorem packBbs_port_fields
    (reg : HolderRegistration h ctx bp2 digest)
    (b : BbsStageOutput L N) (a : BbsVectorPrivacy.Announcements BlsG1 N)
    (fields : b.1 = h.issued.fields h.request a) :
    ctx.bbsStatement (packBbs (L - ctx.disclosedBytes.length) b.1 b.2) h.issued.domain = b.1 := by
  rw [fields]
  change BbsPortStatement.mk _ a.Abar a.Bbar a.D D h.issued.domain = _
  unfold HolderInputs.fields
  rw [reg.disclosures]

private theorem registered_date
    (reg : HolderRegistration h ctx bp2 digest) (commitments : Fin N → BlsG1) (same : commitments = D)
    (d : Agm.Range.Proof BLSScalar BlsG1) (p : Pseudonym.Proof BLSScalar k) :
    (ctx.scalarResult commitments digest d h.pseudonymStatement.nym p).dateStatement = h.dateStatement := by
  rw [same]
  change DateRangePortStatement.mk (D (DateCfg).position) (digest (bytes (ctx.envelope D))) ctx.nonce =
    DateRangePortStatement.mk (D (DateCfg).position) h.digest h.nonce
  rw [reg.envelopeDigest, reg.nonce]

private theorem registered_pm
    (reg : HolderRegistration h ctx bp2 digest) (commitments : Fin N → BlsG1) (same : commitments = D)
    (d : Agm.Range.Proof BLSScalar BlsG1) (p : Pseudonym.Proof BLSScalar k) :
    (ctx.scalarResult commitments digest d h.pseudonymStatement.nym p).pseudonymStatement = h.pseudonymStatement := by
  rw [same]
  change PolynomialPseudonymPortStatement.mk (D ∘ (PmCfg).positions) h.pseudonymStatement.nym
      (digest (bytes (ctx.envelope D))) ctx.nonce =
    PolynomialPseudonymPortStatement.mk (D ∘ (PmCfg).positions) h.pseudonymStatement.nym h.digest h.nonce
  rw [reg.envelopeDigest, reg.nonce]

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "pd" => BbsEphRequest.pairingData registered pairing bp2
local notation "messageHash" => (deviceSignatureRepresentative ∘ h.deviceContext.digest)

/-- Every returned typed holder tuple has a concrete byte frame whose original four checks
    read the exact replies already saved by that successful run. -/
theorem fourEntryHolder_frame_reverifies
    (reg : HolderRegistration h ctx bp2 digest)
    (bounds : HolderWireBounds h ctx) (issuerExponent : BLSScalar) (admitted : h.Admitted issuerExponent)
    (start finish : h.Cache) (b : BbsStageOutput L N) (d : Agm.Range.Proof BLSScalar BlsG1)
    (p : Pseudonym.Proof BLSScalar k) (v : h.DeviceView)
    (returned : (some (b, d, p, v), finish) ∈ support ((fourEntryHolder h).run start)) :
    ∃ env input, frameHolderOutput h ctx (b, d, p, v) = some (env, input) ∧
      (verifyHonestWire (base := registered) (date := DateCfg) (pm := PmCfg) digest pairing bp2 messageHash
        ctx.request env input).run finish = pure (true, finish) := by
  have scalar := fourEntryHolder_scalarEvidence h pd reg.pairingBase reg.issuer issuerExponent admitted
    start finish b d p v returned
  obtain ⟨announcements, fields⟩ := scalar.fields
  obtain ⟨ab, bbsCache, bbsCheck⟩ := scalar.bbs
  obtain ⟨ad, dateCache, dateCheck⟩ := scalar.date
  obtain ⟨ap, pmCache, pmCheck⟩ := scalar.pm
  obtain ⟨_, _, c₃, _, _, _, hDevice⟩ := fourEntryHolder_some h start finish b d p v returned
  obtain ⟨out, hout, sameView, sameCache, notAbort⟩ := h.deviceStage_some c₃ finish v hDevice
  rw [reg.deviceCodec] at hout
  obtain ⟨T, salt, K, tr, body, transfers, viewShape, selected⟩ := view_eq_of_not_aborts notAbort
  obtain ⟨ae, ok, frameRead, frameFits, tailFrame, _, deviceCache⟩ :=
    realMixed_success_frame (C) h.deviceWitness admitted.device c₃ reg.deviceGTNonzero reg.limbBits
      reg.allowedWidth reg.validTransfer reg.deviceCount hout viewShape selected
  have canonicalBbs : (packBbs U b.1 b.2).Canonical ∧ (packBbs U b.1 b.2).nativeProof = b.2 := by
    apply packBbs_correct h.request b.1 h.bbsStatement _ pd b.2 (bbsScalarView ab.1) bbsCheck
    rw [fields]
    exact h.issued.layout h.request h.plan announcements
  let words := packBbs (L - ctx.disclosedBytes.length) b.1 b.2
  have packAt (width : Nat) (sameWidth : U = width) :
      (packBbs width b.1 b.2).Canonical ∧ (packBbs width b.1 b.2).nativeProof = b.2 :=
    sameWidth ▸ canonicalBbs
  have ⟨bbsCanonical, bbsWordsEq⟩ : words.Canonical ∧ words.nativeProof = b.2 := packAt _ reg.hiddenCount
  have pointsSame : words.commitments = D := congrArg BbsPortStatement.commitments fields
  have bbsFields : ctx.bbsStatement words h.issued.domain = b.1 :=
    packBbs_port_fields h ctx bp2 digest reg b announcements fields
  let eph := frameDeviceProof salt ok.first ok.response
  have framedMessage : frameDeviceMessage
      (annexDeviceMessageFields (registered).layout ctx.request.nonce (ctx.outer words.commitments) eph.wire) =
        some ((C).message T salt) := by
    change frameDeviceMessage (ctx.deviceMessageFields words.commitments ok.first.tom salt) =
      some ((C).message T salt)
    rw [pointsSame, ok.tom]
    exact reg.deviceMessage T salt
  let device : RegisteredDeviceFrame ctx words.commitments eph := {
    fits := frameFits
    message := (C).message T salt
    messageFrame := framedMessage
    tom := ok.first.tom
    tomFrame := rfl
    first := deviceTailPoints ok.first
    firstFrame := tailFrame }
  let w : HonestWire ctx := {
    words := words
    dateChallenge := d.c
    dateDigits := dateDigitsOf d scalar.dateSize
    nym := h.pseudonymStatement.nym
    pmProof := p
    nonzeroNym := admitted.pseudonym.1.2.2.2.2.1
    differentNym := admitted.pseudonym.1.2.2.2.2.2
    eph := eph
    device := device
    bounds := bounds words d.c (dateDigitsOf d scalar.dateSize) h.pseudonymStatement.nym p eph
      pointsSame bbsCanonical frameFits
    disclosedWidth := reg.disclosedWidth
    committedWidth := h.plan.count.trans_eq reg.hiddenCount
    canonical := bbsCanonical
    domain := h.issued.domain
    generators := reg.generators
    domainRead := reg.domainRead }
  have wordProof : (w.scalarResult digest).dateProof = d := by
    change Agm.Range.Proof.mk d.c (List.ofFn (dateDigitsOf d scalar.dateSize)) = d
    rw [dateDigitsOf_toList]
  have dateStatement : (w.scalarResult digest).dateStatement = h.dateStatement :=
    registered_date h ctx bp2 digest reg _ pointsSame _ _
  have pmStatement : (w.scalarResult digest).pseudonymStatement = h.pseudonymStatement :=
    registered_pm h ctx bp2 digest reg _ pointsSame _ _
  have deviceStatement : w.deviceStatement.val = SharedBitLocalPrivacy.statementAt (C) T salt := by
    change PublicStatement.mk cfg.bx (List.ofFn (words.commitments ∘ base.layout.layout.position))
        ((C).message T salt) = _
    rw [pointsSame, ← reg.deviceCommitments, reg.limbBits]
  have deviceFirst : w.deviceFirst = ok.first := by
    change (deviceTailPoints ok.first).announcements.withTom ok.first.tom = _
    rw [deviceTailPoints_announcements, bindingTail_withTom]
  have checkDevice := SharedBitWirePrivacy.nativeChecks_of_acceptedView (C) ae ok w.deviceStatement deviceStatement
  let answers : Fin 4 → Answer := ![ab, ad, ap, ae]
  have built : GeneratedSlotChecks digest pairing bp2 messageHash w finish answers := by
    constructor
    · change finish (scalarKey 0 (bbsPortPayload (atNonce registered ctx.request.nonce).bbsPortRequest
        (ctx.bbsStatement words h.issued.domain)
        (bbsPortFirstMsg (atNonce registered ctx.request.nonce).bbsPortRequest
          (ctx.bbsStatement words h.issued.domain) words.nativeProof))) = some ab
      rw [← reg.request, bbsFields, bbsWordsEq]
      exact bbsCache
    · change (bbsPortFs (atNonce registered ctx.request.nonce).bbsPortRequest pd).accepts
        (ctx.bbsStatement words h.issued.domain) words.nativeProof (bbsScalarView ab.1) = true
      rw [← reg.request, bbsFields, bbsWordsEq]
      exact bbsCheck
    · change finish (scalarKey 1 ((DateCfg).payload (w.scalarResult digest).dateStatement
        (((DateCfg).fs base.pedersen).firstMsg (w.scalarResult digest).dateStatement (w.scalarResult digest).dateProof))) =
          some ad
      have pg : h.request.pedersen = base.pedersen := congrArg BbsPortRequest.pedersen reg.request
      rw [dateStatement, wordProof, ← pg]
      exact dateCache
    · change ((DateCfg).fs base.pedersen).accepts (w.scalarResult digest).dateStatement
        (w.scalarResult digest).dateProof (bbsScalarView ad.1) = true
      have pg : h.request.pedersen = base.pedersen := congrArg BbsPortRequest.pedersen reg.request
      rw [dateStatement, wordProof, ← pg]
      exact dateCheck
    · change finish (scalarKey 2 ((PmCfg).payload (w.scalarResult digest).pseudonymStatement
        (((PmCfg).fs base.pedersen).firstMsg (w.scalarResult digest).pseudonymStatement p))) = some ap
      have pg : h.request.pedersen = base.pedersen := congrArg BbsPortRequest.pedersen reg.request
      rw [pmStatement, ← pg]
      exact pmCache
    · change ((PmCfg).fs base.pedersen).accepts (w.scalarResult digest).pseudonymStatement p
        (bbsScalarView ap.1) = true
      have pg : h.request.pedersen = base.pedersen := congrArg BbsPortRequest.pedersen reg.request
      rw [pmStatement, ← pg]
      exact pmCheck
    · change finish (.inr ((C).message T salt, eph.wire.tail)) = some ae
      exact sameCache ▸ deviceCache
    · change nativeDeviceChecks (cfg := cfg) p256_order_annihilates messageHash base.pedersen tomGT tomHT
        w.deviceStatement (⟨w.deviceFirst, ok.response⟩, ae.2)
      rw [deviceFirst]
      rw [reg.deviceY0, reg.deviceY1, reg.deviceGT, reg.deviceHT] at checkDevice
      exact checkDevice
  have frameReturn : frameHolderOutput h ctx (b, d, p, v) = some (w.envelope, w.presentation) := by
    have readView : frameDeviceView cfg v = some eph := sameView ▸ frameRead
    simp only [frameHolderOutput, readView, Option.bind_eq_bind, Option.bind_some, scalar.dateSize, dite_true]
    rfl
  exact ⟨w.envelope, w.presentation, frameReturn, verifyHonestWire_cached digest pairing bp2 messageHash w finish answers reg.schema built⟩

/-- Starting with the original emitted octets, the verifier accepts every successful return
    of the registered wallet and performs only cache reads. -/
theorem registeredFourEntryWallet_success_reverifies
    (reg : HolderRegistration h ctx bp2 digest)
    (bounds : HolderWireBounds h ctx) (issuerExponent : BLSScalar) (admitted : h.Admitted issuerExponent)
    (start finish : h.Cache) (env : Octets) (input : ByteArray)
    (returned : (some (env, input), finish) ∈ support ((registeredFourEntryWallet h ctx).run start)) :
    (verifyHonestWire (base := registered) (date := DateCfg) (pm := PmCfg) digest pairing bp2 messageHash
      ctx.request env input).run finish = pure (true, finish) := by
  change (some (env, input), finish) ∈ support
    ((fun result => (result.1.bind (frameHolderOutput h ctx), result.2)) <$> (fourEntryHolder h).run start)
    at returned
  rw [support_map] at returned
  obtain ⟨⟨_ | ⟨b, d, p, v⟩, reached⟩, supported, same⟩ := returned
  · have impossible := congrArg Prod.fst same
    cases impossible
  · have sameCache : reached = finish := congrArg Prod.snd same
    subst reached
    have sameFrame : frameHolderOutput h ctx (b, d, p, v) = some (env, input) := congrArg Prod.fst same
    obtain ⟨outEnv, outInput, emitted, accepted⟩ := fourEntryHolder_frame_reverifies h ctx bp2 digest pairing
      reg bounds issuerExponent admitted start finish b d p v supported
    have sameBytes := Option.some.inj (emitted.symm.trans sameFrame)
    cases sameBytes
    exact accepted

include pairing in
/-- The registered byte writer preserves the typed holder's abort probability at any
    starting cache for which the registered honest-prover premises hold. -/
theorem registeredFourEntryWallet_abort_eq
    (reg : HolderRegistration h ctx bp2 digest)
    (bounds : HolderWireBounds h ctx) (issuerExponent : BLSScalar) (admitted : h.Admitted issuerExponent)
    (start : h.Cache) :
    Pr{let z ← (registeredFourEntryWallet h ctx).run start}[z.1 = none] =
      Pr{let z ← (fourEntryHolder h).run start}[z.1 = none] := by
  change Pr{let z ← (fun result => (result.1.bind (frameHolderOutput h ctx), result.2)) <$>
    (fourEntryHolder h).run start}[z.1 = none] = _
  rw [prEvent_map]
  apply prEvent_congr_of_support
  rintro ⟨_ | ⟨b, d, p, v⟩, finish⟩ supported
  · simp
  · obtain ⟨env, input, emitted, _⟩ := fourEntryHolder_frame_reverifies h ctx bp2 digest pairing
      reg bounds issuerExponent admitted start finish b d p v supported
    change frameHolderOutput h ctx (b, d, p, v) = none ↔ some (b, d, p, v) = none
    rw [emitted]
    simp

end DeviceBinding.AcceptedTranscript.G2

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2SeparatePAHolder
import DeviceBinding.G2RegisteredCompleteness

/-! # Release and registered verification of the separate-PA presentation

The internal projected view never leaves the wallet. Finalization reads the
selected full answer from the actual exit cache. Only the resulting four-entry
frame, with one response to each independent PA challenge, is released.
-/

open OracleComp OracleSpec Socket Star ENNReal

namespace DeviceBinding.AcceptedTranscript.G2.SeparatePA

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

variable {base : BbsEphRequest h.deviceContext.stmt.commitments.length N L}
local notation "registered" => holderVerifierBase cfg base
variable (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
variable (bp2 : BlsG2) (digest : ByteArray → BindingDigest)

/-- Serialize the four proofs in the registered order. The device message and
tail for the lookup are recomputed from the same words that are serialized.
The list length is checked before any field responder is indexed. -/
def release (a : PrivateOutput h) (cache : Table h) : Option (Octets × ByteArray) := do
  let (b,d,p,v,rs) := a
  let eph ← frameDeviceView cfg v
  let words := packBbs (L - ctx.disclosedBytes.length) b.1 b.2
  let message ← frameDeviceMessage
    (annexDeviceMessageFields (registered).layout ctx.request.nonce (ctx.outer words.commitments) eph.wire)
  let answer ← cache (.inr (message,eph.wire.tail))
  if len : rs.length = 128 then
    if width : d.digits.length = (DateCfg).digitCount then
      let sm := fun i : SMRound =>
        let state := rs.get ⟨i.val, by rw [len]; exact i.isLt⟩
        { eph.responses.sm i with pa := state.prepared.2 (fieldChallenge (answer.2.2.pa i) : TomScalar) }
      let final : EPHProofFrame Count cfg.reps := { eph with responses := { eph.responses with sm := sm } }
      let dateWords := frameDateRangeProof d.c (dateDigitsOf d width)
      let pmWords := framePolynomialPseudonymProof h.pseudonymStatement.nym p
      some (ctx.envelope words.commitments,
        ctx.presentation words dateWords pmWords (octets (final.encode cfg)))
    else none
  else none

/-- Fixed DATE tape. No held state or internal projected transcript is exposed. -/
noncomputable def wallet : ScalarRun (FullReply h) (Option (Octets × ByteArray)) :=
  fun cache => (fun z => (z.1.bind (fun a => release h ctx a z.2), z.2)) <$> (holder h).run cache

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

/-- The four registered slot checks of the projected holder are reconstructed
as in G2FourAccept, then the actual response vector is installed before the
byte verifier runs. The cache may contain arbitrary prior answers. -/
theorem release_reverifies
    (reg : HolderRegistration h ctx bp2 digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096)
    (issuerExponent : BLSScalar) (admitted : h.Admitted issuerExponent)
    (initial finalCache : Table h) (a : PrivateOutput h)
    (ho : (some a, finalCache) ∈ support ((holder h).run initial)) :
    ∃ env input, release h ctx a finalCache = some (env,input) ∧
      (verifyHonestWire (base := registered) (date := DateCfg) (pm := PmCfg) digest pairing bp2 messageHash
        ctx.request env input).run finalCache = pure (true,finalCache) := by
  rcases a with ⟨b,d,p,v,rs⟩
  let start := projectCache initial
  let finish := projectCache finalCache
  have returned : (some (b,d,p,v),finish) ∈ support ((fourEntryHolder h).run start) :=
    holder_support h initial finalCache _ ho
  have bounds := holderWireBounds_of_disclosureWidth h ctx bp2 digest reg raw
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
  have shape : v = (T, some (salt,K,tr,body)) := sameView.symm.trans viewShape
  have valid := holder_valid h admitted.device.secretNonzero initial finalCache b d p v rs ho shape
  rw [reg.deviceGT,reg.deviceHT] at valid
  have matched : List.Forall₂ (ValidHeld tomGT tomHT w.deviceFirst.linkedPoint)
      (List.ofFn w.deviceFirst.sm) rs := by
    rw [deviceFirst, ok.linked, ok.rounds]
    exact valid
  have len : rs.length = 128 := matched.length_eq.symm.trans List.length_ofFn
  let held := heldRounds rs matched
  obtain ⟨answer, cached, accepted⟩ :=
    reverify digest pairing bp2 messageHash w held raw reg.validTransfer reg.schema finalCache answers built
  refine ⟨w.envelope, (reframe w held answer.2.2.pa raw reg.validTransfer).presentation, ?_, accepted⟩
  change finalCache (.inr ((C).message T salt, eph.wire.tail)) = some answer at cached
  have readView : frameDeviceView cfg v = some eph := sameView ▸ frameRead
  dsimp only [words] at framedMessage
  simp only [release, readView, Option.bind_eq_bind, Option.bind_some, framedMessage, cached,
    len, scalar.dateSize, dite_true]
  rfl

/-- Direct byte-level success on an arbitrary initial separate-PA table. -/
theorem wallet_success
    (reg : HolderRegistration h ctx bp2 digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096)
    (x : BLSScalar) (admitted : h.Admitted x)
    (start finish : Table h) (env : Octets) (input : ByteArray)
    (returned : (some (env,input),finish) ∈ support ((wallet h ctx).run start)) :
    (verifyHonestWire (base := registered) (date := DateCfg) (pm := PmCfg) digest pairing bp2 messageHash
      ctx.request env input).run finish = pure (true,finish) := by
  simp only [wallet, StateT.run, support_map, Set.mem_image] at returned
  obtain ⟨⟨_ | a, reached⟩, supported, same⟩ := returned
  · have impossible := congrArg Prod.fst same
    cases impossible
  · have sameCache : reached = finish := congrArg Prod.snd same
    subst reached
    have sameFrame : release h ctx a finish = some (env,input) := congrArg Prod.fst same
    obtain ⟨_,_,emitted,accepted⟩ :=
      release_reverifies h ctx bp2 digest pairing reg raw x admitted start finish a supported
    cases Option.some.inj (emitted.symm.trans sameFrame)
    exact accepted

/-- Count a missing presentation or a verifier rejection as failure. Verification
is performed on exactly the bytes and table returned by the wallet. -/
noncomputable def checkBytes (a : Octets × ByteArray) (finish : Table h) : ProbComp (Bool × Table h) :=
  (verifyHonestWire (base := registered) (date := DateCfg) (pm := PmCfg) digest pairing bp2 messageHash
    ctx.request a.1 a.2).run finish

theorem wallet_failure_eq
    (reg : HolderRegistration h ctx bp2 digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096)
    (x : BLSScalar) (admitted : h.Admitted x) (start : Table h) :
    Pr{let z ← checkReturned ((wallet h ctx).run start) (checkBytes h ctx bp2 digest pairing)}[z.1 = false] =
      Pr{let z ← (holder h).run start}[z.1 = none] := by
  rw [checkReturned_failure _ _ (fun a finish =>
    wallet_success h ctx bp2 digest pairing reg raw x admitted start finish a.1 a.2)]
  simp only [wallet, StateT.run, prEvent_map]
  apply prEvent_congr_of_support
  rintro ⟨_ | a,finish⟩ supported
  · simp
  · obtain ⟨_,_,emitted,_⟩ := release_reverifies h ctx bp2 digest pairing reg raw x admitted start finish a supported
    change release h ctx a finish = none ↔ some a = none
    rw [emitted]
    simp

theorem wallet_failure_le
    (reg : HolderRegistration h ctx bp2 digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096)
    (x : BLSScalar) (admitted : h.Admitted x) (signerTail : ℝ≥0∞)
    (hDigest : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      let T := SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho
      let α := zeroRepresentativeMass (h.deviceContext.message T) h.deviceContext.digest
      (α + SignatureRetry.chordBudget * (1 - α)) ^ h.deviceContext.cap ≤ signerTail) :
    Pr{let z ← checkReturned ((wallet h ctx).run (fun _ => none)) (checkBytes h ctx bp2 digest pairing)}[z.1 = false] ≤ h.abortLoss signerTail + bbsAttemptSamplerLoss U N :=
  (wallet_failure_eq h ctx bp2 digest pairing reg raw x admitted _).trans_le
    (holder_abort_le h x admitted signerTail hDigest)

end DeviceBinding.AcceptedTranscript.G2.SeparatePA

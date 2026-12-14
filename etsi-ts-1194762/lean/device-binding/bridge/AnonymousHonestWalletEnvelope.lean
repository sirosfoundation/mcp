-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousHonestEnvelope
import DeviceBinding.G1WalletCompleteness
import DeviceBinding.G2FourAccept
import AnonymousIssuerDeploymentAccountability
import DeviceBinding.G9PhysicalReadback

namespace DeviceBinding.AcceptedTranscript.G2
open OracleComp OracleSpec Socket Star G9 CanonicalFourSlot G1
open DeviceBinding.AnonymousEnrollment.Search.Runtime.HonestSource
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

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "pd" => BbsEphRequest.pairingData registered pairing bp2
include pairing in
theorem holder_emits_honestWire
    (reg : HolderRegistration h ctx bp2 digest)
    (bounds : HolderWireBounds h ctx) (issuerExponent : BLSScalar) (admitted : h.Admitted issuerExponent)
    (start finish : h.Cache) (b : BbsStageOutput L N) (d : Agm.Range.Proof BLSScalar BlsG1)
    (p : Pseudonym.Proof BLSScalar k) (v : h.DeviceView)
    (returned : (some (b, d, p, v), finish) ∈ support ((fourEntryHolder h).run start)) :
    ∃ w : HonestWire ctx, frameHolderOutput h ctx (b,d,p,v) = some (w.envelope,w.presentation) := by
  have scalar := fourEntryHolder_scalarEvidence h pd reg.pairingBase reg.issuer issuerExponent admitted
    start finish b d p v returned
  obtain ⟨announcements, fields⟩ := scalar.fields
  obtain ⟨ab, bbsCache, bbsCheck⟩ := scalar.bbs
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
  have frameReturn : frameHolderOutput h ctx (b, d, p, v) = some (w.envelope, w.presentation) := by
    have readView : frameDeviceView cfg v = some eph := sameView ▸ frameRead
    simp only [frameHolderOutput, readView, Option.bind_eq_bind, Option.bind_some, scalar.dateSize, dite_true]
    rfl
  exact ⟨w,frameReturn⟩


include pairing in
theorem registeredReal_wire
    (reg : HolderRegistration h ctx bp2 digest)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (x : BLSScalar)
    (valid : h.Admitted x) (start finish : h.Cache) (a : h.Output)
    (ret : (some a,finish) ∈ support ((registeredReal h).run start)) :
    ∃ w : HonestWire ctx, frameHolderOutput h ctx a = some (w.envelope,w.presentation) := by
  have hc := (Set.ext_iff.mp (support_eq_of_evalDistEq (registeredReal_eq_fixedDateMixture h start)) (some a,finish)).mp ret
  obtain ⟨t,_,got⟩ := (mem_support_bind_iff _ _ _).mp hc
  let htape := { h with dateTape := t }
  have regT : HolderRegistration htape ctx bp2 digest := by cases reg; constructor <;> assumption
  have validT : htape.Admitted x := by
    rcases valid with ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, hm⟩, he⟩
    exact ⟨hb, hi, hc, hlo, hhi, hp, ⟨pos, ⟨hm.generators, hm.commitments, hm.messages, hm.openings⟩⟩, he⟩
  have widths := holderWireBounds_of_disclosureWidth htape ctx bp2 digest regT raw
  obtain ⟨b,d,p,v⟩ := a
  exact holder_emits_honestWire htape ctx bp2 digest pairing regT widths x validT start finish
    b d p v (fourEntryHolderWideBbs_support_subset htape start got)

end DeviceBinding.AcceptedTranscript.G2

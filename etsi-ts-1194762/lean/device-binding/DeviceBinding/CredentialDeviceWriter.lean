-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1WalletCompleteness

/-! # The registered writer preserves the actual prepared openings

Revisit the writer's successful construction (G2FourAccept) to expose
the honest wire instead of erasing it after acceptance. This lets a
different typed credential use the original private blindings directly.
There is no conversion from public points to discrete logarithms. -/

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

variable {base : BbsEphRequest h.deviceContext.stmt.commitments.length N L}
local notation "registered" => holderVerifierBase cfg base
variable (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
variable (bp2 : BlsG2) (digest : ByteArray → BindingDigest)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "pd" => BbsEphRequest.pairingData registered pairing bp2
local notation "messageHash" => (deviceSignatureRepresentative ∘ h.deviceContext.digest)

include pairing in
theorem fourEntryHolder_actualOpenings
    (reg : HolderRegistration h ctx bp2 digest)
    (bounds : HolderWireBounds h ctx) (issuerExponent : BLSScalar) (admitted : h.Admitted issuerExponent)
    (start finish : h.Cache) (b : BbsStageOutput L N) (d : Agm.Range.Proof BLSScalar BlsG1)
    (p : Pseudonym.Proof BLSScalar k) (v : h.DeviceView)
    (returned : (some (b, d, p, v), finish) ∈ support ((fourEntryHolder h).run start)) :
    ∃ env input, ∃ o : RegisteredWireOutput registered DateCfg PmCfg digest,
      frameHolderOutput h ctx (b,d,p,v) = some (env,input) ∧
      readRegisteredWireOutput registered DateCfg PmCfg digest ctx.request env input = some o ∧
      o.request.nonce = ctx.request.nonce ∧
      (BbsPortStatement.ofNative L N o.output.bbs.statement).commitments = D := by
  have scalar := fourEntryHolder_scalarEvidence h pd reg.pairingBase reg.issuer issuerExponent admitted
    start finish b d p v returned
  obtain ⟨announcements, fields⟩ := scalar.fields
  obtain ⟨ab, _, bbsCheck⟩ := scalar.bbs
  obtain ⟨_, _, c₃, _, _, _, hDevice⟩ := fourEntryHolder_some h start finish b d p v returned
  obtain ⟨out, hout, sameView, _, notAbort⟩ := h.deviceStage_some c₃ finish v hDevice
  rw [reg.deviceCodec] at hout
  obtain ⟨T, salt, K, tr, body, transfers, viewShape, selected⟩ := view_eq_of_not_aborts notAbort
  obtain ⟨_, ok, frameRead, frameFits, tailFrame, _, _⟩ :=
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
  have ⟨bbsCanonical, _⟩ : words.Canonical ∧ words.nativeProof = b.2 := packAt _ reg.hiddenCount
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
  obtain ⟨o,rb⟩ := w.readback digest reg.schema
  refine ⟨w.envelope,w.presentation,o,frameReturn,rb.read,rb.nonce,?_⟩
  rw [rb.bbsStatement]
  exact pointsSame

end DeviceBinding.AcceptedTranscript.G2

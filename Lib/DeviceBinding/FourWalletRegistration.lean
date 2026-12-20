-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1WalletCompleteness

/-! # Registration of the four-entry wallet before sampling the common blindings -/

namespace DeviceBinding.AcceptedTranscript.G1

open G9 G2 Socket

variable {L N U k limbs : Nat} {cfg : TransferConfig}
variable {base : BbsEphRequest limbs N L} {date : DateRangePortConfig N}
variable {pm : PolynomialPseudonymPortConfig N k} {ctx : RegisteredFrameContext base date pm}

/-- The verifier's checks on the issuer generators, independent of wallet randomness. -/
abbrev WalletGeneratorChecks (base : BbsEphRequest limbs N L) : Prop :=
  ((base.generators.Q1 :: List.ofFn base.generators.H).all
    (fun point => point != 0 && point != base.generators.P1)) = true ∧
  (base.generators.Q1 :: List.ofFn base.generators.H).Nodup

/-- Domain separation uses the complete registered header, including the schema bytes. -/
abbrev WalletDomainRead (base : BbsEphRequest limbs N L) (domain : BLSScalar) : Prop :=
  base.hashToScalar bbsDomainDst
    (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
    some domain

/-- Transport the prover's Tom vector to the registered device width before
applying the totality result for the signing preimage. -/
private theorem messageAtContext
    (C : SharedBitLocalPrivacy.Context BlsG1 TomPoint base.transfer)
    (points : Fin N → BlsG1) (cap sets : Nat) (digest : ByteArray → BindingDigest)
    (configured : C = ctx.deviceContext points cap sets digest)
    (count : C.stmt.commitments.length = limbs) (coreWidth : N ≤ L)
    (T : Fin C.stmt.commitments.length → TomPoint) (salt : DeviceSignatureSalt) :
    frameDeviceMessage (ctx.deviceMessageFields points (T ∘ Fin.cast count.symm) salt) =
      some (C.message T salt) := by
  subst C
  exact (ctx.deviceContext_message_total points cap sets digest coreWidth T salt).1

/-- Separate the dependent change of limb count from constructing a holder.
All device projections come from the single registered context at the BBS points. -/
private theorem registrationOfContext
    (h : FourEntryHolderConfig L N U k TomPoint cfg)
    (count : h.deviceContext.stmt.commitments.length = limbs)
    (frame : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
    (cap sets : Nat) (digest : ByteArray → BindingDigest)
    (schema : NamesSchema frame.request base.scope.issuerSchema digest)
    (request : h.request = (atNonce (holderVerifierBase cfg base) frame.request.nonce).bbsPortRequest)
    (disclosures : h.issued.disclosed = publicDisclosed (ctx := frame))
    (hiddenCount : U = L - frame.disclosedBytes.length)
    (disclosedWidth : frame.disclosedBytes.length ≤ L)
    (issuer : base.issuer = h.issued.pk)
    (generators : WalletGeneratorChecks base)
    (domainRead : WalletDomainRead base h.issued.domain)
    (nonce : h.nonce = frame.nonce)
    (envelopeDigest : h.digest = digest (bytes (frame.envelope (h.issued.core.points h.request.pedersen))))
    (codec : h.deviceCodec = registeredDevicePointEncoding)
    (device : h.deviceContext = frame.deviceContext (h.issued.core.points h.request.pedersen) cap sets digest)
    (bits : base.layout.deviceAttribute.bits = cfg.bx)
    (valid : cfg.Valid) :
    registrationAtLimbCount (h := h) (base := base) count frame h.issued.bp₂ digest := by
  subst limbs
  change HolderRegistration h frame h.issued.bp₂ digest
  have coreWidth : N ≤ L := (h.plan.count.trans_eq hiddenCount).trans (Nat.sub_le L _)
  refine ⟨schema, request, disclosures, hiddenCount, disclosedWidth, rfl, issuer, generators,
    domainRead, nonce, envelopeDigest, codec, congrArg (·.Y0) device, congrArg (·.Y1) device,
    congrArg (·.GT) device, congrArg (·.HT) device, ?_, ?_, ?_, valid, ?_, ?_, ?_⟩
  · have eq : h.deviceContext.GT = tomGT := congrArg (·.GT) device
    rw [eq]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  · exact (congrArg (fun c => c.stmt.limbBits) device).symm
  · rw [← bits]
    exact base.layout.deviceAttribute.bitsAllowed
  · rw [← bits]
    exact base.layout.deviceAttribute.limbCount
  · exact congrArg (fun c => c.stmt.commitments) device
  · intro T salt
    exact messageAtContext (ctx := frame) h.deviceContext _ cap sets digest device rfl coreWidth T salt

namespace PublicParameters

variable (pub : PublicParameters ctx U) (w : PrivateCredential L)

/-- Static disclosed scalars and issuer parameters suffice for registration
at every choice of wallet blindings, even before testing for identity points. -/
theorem walletRegistration
    (disclosures : (fun i => if pub.shown i then some (w.messages i) else none) = publicDisclosed (ctx := ctx))
    (hiddenCount : U = L - ctx.disclosedBytes.length)
    (disclosedWidth : ctx.disclosedBytes.length ≤ L)
    (generators : WalletGeneratorChecks base)
    (domainRead : WalletDomainRead base pub.domain)
    (bits : base.layout.deviceAttribute.bits = base.transfer.bx)
    (valid : base.transfer.Valid) :
    ∀ r, let D := (pub.issued w r).core.points base.pedersen
      registrationAtLimbCount (h := pub.holder w r D) (base := base)
        (ctx.deviceContext_length D _ _ _) ctx pub.bp₂ pub.digest := by
  intro r D
  exact registrationOfContext (base := base) (pub.holder w r D) (ctx.deviceContext_length D _ _ _)
    ctx pub.deviceCap pub.transferSets pub.digest pub.schema rfl disclosures hiddenCount
    disclosedWidth rfl generators domainRead rfl rfl rfl rfl bits valid

/-- When all signed positions are hidden, the registered disclosure reader
and the plan's enumeration supply both scalar agreement and the hidden count.
The conclusion is the registration premise of `walletCompleteness`. -/
theorem walletRegistrationAllHidden
    (hidden : ∀ i, pub.shown i = false)
    (empty : ctx.disclosedBytes = [])
    (generators : WalletGeneratorChecks base)
    (domainRead : WalletDomainRead base pub.domain)
    (bits : base.layout.deviceAttribute.bits = base.transfer.bx)
    (valid : base.transfer.Valid) :
    ∀ r, let D := (pub.issued w r).core.points base.pedersen
      (∀ j, D j ≠ 0) → registrationAtLimbCount (h := pub.holder w r D) (base := base)
        (ctx.deviceContext_length D _ _ _) ctx pub.bp₂ pub.digest := by
  have table : ctx.disclosed = [] := by
    simpa [empty] using ctx.disclosureRead
  have width : U = L - ctx.disclosedBytes.length := by
    have len := congrArg List.length pub.plan.enumeration
    simpa [hidden, empty] using len
  intro r _ _
  refine pub.walletRegistration w ?_ width (by simp [empty]) generators domainRead bits valid r
  funext i
  simp [hidden, publicDisclosed, table]

end PublicParameters
end DeviceBinding.AcceptedTranscript.G1

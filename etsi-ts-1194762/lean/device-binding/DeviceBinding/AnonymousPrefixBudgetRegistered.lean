-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetNonce

/-! # The registered bytes identify the sampled nonce at both raw addresses -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket
open SharedShaReplay.AuxiliaryCommon AcceptedTranscript CanonicalFourSlot

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {limbs N L : Nat} {base : BbsEphRequest limbs N L}
variable {request : AnnexPresentationRequest} (registration : AnnexRequestRegistration base request)

/-- The selected original's device signing address itself carries the nonce,
before either SHA-256 call used to derive its SHAKE address. -/
theorem registeredMessageFitsNonce (nonce : AnnexVerifierNonce) (sameNonce : request.nonce = nonce.val)
    (o : BbsEphOutput registration.native) (reply : BindingDigest) :
    deviceMessageFitsNonce (.sha (signingTarget (bbsEphDevicePort registration.native) o).message reply) nonce :=
  originalMessageFitsNonce nonce (registration.native_bounds.1.trans sameNonce) o reply

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

/-- The selected original's exact BBS challenge preimage carries the same
nonce. The proof uses the registered native statement and exact first
message from the original checked byte read. -/
theorem registeredBbsB0FitsNonce (nonce : AnnexVerifierNonce) (sameNonce : request.nonce = nonce.val)
    (o : BbsEphOutput registration.native) (reply : BindingDigest)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2) :
    bbsB0FitsNonce base (.sha (b0Key (bytes o.bbs.challengePayload) bbsTag) reply) nonce := by
  let r := registration.native.bbsPortRequest
  let s := BbsPortStatement.ofNative L N o.bbs.statement
  let f := bbsPortFirstMsg r s o.bbs.proof
  let pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT := ⟨pairing, bp2, o.bbs.issuer⟩
  have port : configuredBbsPortRequest base.layout nonce.val base.scope base.generators base.pedersen = r := by
    change configuredBbsPortRequest base.layout nonce.val base.scope base.generators base.pedersen =
      configuredBbsPortRequest base.layout request.nonce base.scope base.generators base.pedersen
    rw [sameNonce]
  have payload : bbsPortPayload r s f = bytes o.bbs.challengePayload := by
    have first := bbsPortFs_first_native r pd s o.bbs.proof
    change f.native = Agm.Bbs.firstMsg (s.native r) o.bbs.proof at first
    have statement : s.native r = o.bbs.statement := (readBbsVerifierInput_fitsPort o.bbsRead).2
    unfold bbsPortPayload BbsVerifierInput.challengePayload
    rw [first, statement]
  refine ⟨s, f, ?_⟩
  rw [port, payload]

end DeviceBinding.AnonymousEnrollment

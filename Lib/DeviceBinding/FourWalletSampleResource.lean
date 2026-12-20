-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1SampleBoundary
import DeviceBinding.FourWalletEndpoint

/-! # The issuer sample and the issued six-message wallet

Both transformations refer to the issued holder in the original
four-entry example. The bound 2⁻¹²³ is a completeness allowance
under the frame-specific salt condition. It is not a security level. -/

namespace DeviceBinding.AcceptedTranscript.FourWallet.Parameters

open AnonymousEnrollment G9 G2 G1 G1.Adaptive Socket OracleComp OracleSpec ENNReal CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxRecDepth 9000
set_option maxHeartbeats 2600000

variable (p : Parameters) (n : Nonce)
variable (d : {s : P256Scalar // s ≠ 0}) (exponent : (Fin 6 → BLSScalar) → BLSScalar)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "base₆" => p.base policy.readDisclosed n
local notation "pub" => p.publicData policy.readDisclosed n
local notation "w" => credential d p.gen p.domain p.x (exponent (messages d))

/-- A generator of the public serialized view can be converted into
a generator of acceptable issuer pairs. A source of pairs can be used
to simulate this view. The registered statement determines the entire
public data of the two transformations. -/
theorem sampleResource
    (ok : p.Signable d (exponent (messages d)))
    (salts : FourWalletRetry.FrameSaltFibres (p.context policy.readDisclosed n) p.digest)
    (nd : ∀ a, pairing a p.bp₂ = 0 → a = 0) :
    let holder := w
    let params := pub
    policy.issue (configuredCoreIssuer _ (p.signingKey n) exponent) () (rawMessages d) =
      some (holder.signaturePoint, holder.signatureExponent) ∧
    (∀ candidate, pairMiss params pairing (proposedPoints params <$> candidate) ≤
      (2 ^ 123 : ℝ≥0∞)⁻¹ + viewDistance (params.wallet holder) candidate) ∧
    (∀ src, viewDistance (params.wallet holder) (usingSource params pairing src) ≤
      preparationSamplerLoss 6 + params.stageLoss + pairMiss params pairing src) := by
  obtain ⟨issued,_,_,honest,simulation⟩ := p.issuedWalletOnFrames n d exponent pairing ok salts
  exact ⟨issued,fun c => fromView pub pairing _ c _ _ honest le_rfl,
    fun src => fromPair pub pairing src p.x rfl nd _ _ simulation⟩

end DeviceBinding.AcceptedTranscript.FourWallet.Parameters

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletJoint
import DeviceBinding.FourWalletIssuanceSigning
import DeviceBinding.FourWalletSalt

/-! The same registered wallet from successful raw issuance to the
completeness and simulation games. All challenge reads in these games use
the logical mixed oracle, initially empty. -/

namespace DeviceBinding.AcceptedTranscript.FourWallet.Parameters
open AnonymousEnrollment G9 G2 G1 Socket OracleComp OracleSpec ENNReal CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxRecDepth 9000
set_option maxHeartbeats 2400000

variable (p : Parameters) (n : Nonce)
variable (d : {s : P256Scalar // s ≠ 0}) (exponent : (Fin 6 → BLSScalar) → BLSScalar)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "base₆" => p.base policy.readDisclosed n
local notation "pub" => p.publicData policy.readDisclosed n
local notation "w" => credential d p.gen p.domain p.x (exponent (messages d))

/-- The signer domain is read under the registered key and the full header. -/
noncomputable def signingKey : ConfiguredBbsSigningKey ((base₆).issuerSetup p.bp₂) :=
  ⟨p.x, issuer_nonzero _ _ p.x_ne p.bp_ne, p.domain, p.domain_registered _ n⟩

theorem key_provisioned :
    ((base₆).issuerSetup p.bp₂).provisionKey p.x = some (p.signingKey n) :=
  BbsIssuerSetup.provisionKey_of_domain _ _ (issuer_nonzero _ _ p.x_ne p.bp_ne) (p.domain_registered _ _)

/-- A single raw issuance supplies the signature, every clean holder
preparation, and both wallet endpoints. No successful signing, clean
preparation, retry inequality, or successful verification is assumed.
The signing exponent and the public hash interpretations remain parameters. -/
theorem issuedWallet
    (ok : p.Signable d (exponent (messages d)))
    (salts : FourWalletRetry.SmallSaltFibres p.digest) :
    let holder := w
    let ctx := p.context policy.readDisclosed n
    let params := pub
    policy.issue (configuredCoreIssuer _ (p.signingKey n) exponent) () (rawMessages d) =
      some (holder.signaturePoint, holder.signatureExponent) ∧
    (fun i => policy.encode (rawMessages d i)) = holder.messages ∧
    pairing holder.signaturePoint (p.pk + holder.signatureExponent • p.bp₂) =
      pairing (Bm p.gen p.domain holder.messages) p.bp₂ ∧
    params.admitted holder p.x ∧
    params.disclosedMatches holder ∧ params.nymMatches holder ∧
    (∃ r, let D := (params.issued holder r).core.points p.ped
      (∀ j, D j ≠ 0) ∧ (params.holder holder r D).Admitted p.x ∧
      registrationAtLimbCount (h := params.holder holder r D) (base := base₆)
        (ctx.deviceContext_length D _ _ _) ctx p.bp₂ p.digest) ∧
    (Pr{let b ← (params.wallet holder >>= verifyWalletObservation ctx p.bp₂ p.digest pairing)}[b = false]
      ≤ (2 ^ 123 : ℝ≥0∞)⁻¹) ∧
    viewDistance (params.wallet holder) (params.simulator p.x) ≤
      preparationSamplerLoss 6 + params.stageLoss := by
  exact ⟨(issue_credential d (p.signingKey n) exponent ok.exponent ok.denominator ok.point).1,
    raw_encode d, credential_pairing d (p.signingKey n) exponent pairing ok.denominator ok.point,
    p.admitted _ _ _ _ ok, p.disclosure_match _ _ _ _, p.pseudonym_match _ _ _ _,
    p.clean_preparation _ _ _ _ ok, p.simultaneous _ _ _ _ pairing ok (salts.digestBound _)⟩

/-- The wallet failure allowance is strictly smaller than one. In particular
the empty-table experiment has a successful return accepted by its verifier. -/
theorem positive_acceptance_of_digestBound
    (ok : p.Signable d (exponent (messages d)))
    (salts : FourWalletRetry.DigestBound (p.context policy.readDisclosed n) p.digest) :
    0 < Pr{let b ← ((pub).wallet w >>=
      verifyWalletObservation (p.context policy.readDisclosed n) p.bp₂ p.digest pairing)}[b = true] := by
  have bound := (p.simultaneous policy.readDisclosed n d _ pairing ok salts).1
  have small : (2 ^ 123 : ℝ≥0∞)⁻¹ < 1 := by norm_num
  have lt := lt_of_le_of_lt bound small
  let check := (pub).wallet w >>= verifyWalletObservation (p.context policy.readDisclosed n) p.bp₂ p.digest pairing
  have h := prEvent_eq_prEvent_and_add_prEvent_and_not check (fun _ => True) (· = false)
  have both : Pr{let b ← check}[b = false] + Pr{let b ← check}[b = true] = 1 := by simpa using h.symm
  by_contra! hz
  change Pr{let b ← check}[b = true] ≤ 0 at hz
  rw [nonpos_iff_eq_zero.mp hz, add_zero] at both
  exact (ne_of_lt lt) both


theorem positive_acceptance
    (ok : p.Signable d (exponent (messages d)))
    (salts : FourWalletRetry.SmallSaltFibres p.digest) :
    0 < Pr{let b ← ((pub).wallet w >>=
      verifyWalletObservation (p.context policy.readDisclosed n) p.bp₂ p.digest pairing)}[b = true] :=
  p.positive_acceptance_of_digestBound n d exponent pairing ok (salts.digestBound _)

/-- The operational witness needs a salt count only at prefixes from
this request. It imposes no assumptions on other registrations or on
arbitrarily long inputs. The issuance and both experiments use one wallet. -/
theorem issuedWalletOnFrames
    (ok : p.Signable d (exponent (messages d)))
    (salts : FourWalletRetry.FrameSaltFibres (p.context policy.readDisclosed n) p.digest) :
    let holder := w
    let ctx := p.context policy.readDisclosed n
    let params := pub
    let run := params.wallet holder >>= verifyWalletObservation ctx p.bp₂ p.digest pairing
    policy.issue (configuredCoreIssuer _ (p.signingKey n) exponent) () (rawMessages d) =
      some (holder.signaturePoint, holder.signatureExponent) ∧
    params.admitted holder p.x ∧
    (0 < Pr{let b ← run}[b = true]) ∧
    (Pr{let b ← run}[b = false] ≤ (2 ^ 123 : ℝ≥0∞)⁻¹) ∧
    viewDistance (params.wallet holder) (params.simulator p.x) ≤
      preparationSamplerLoss 6 + params.stageLoss :=
  ⟨(issue_credential d (p.signingKey n) exponent ok.exponent ok.denominator ok.point).1,
   p.admitted _ _ _ _ ok,
   p.positive_acceptance_of_digestBound n d exponent pairing ok salts.digestBound,
   p.simultaneous _ _ _ _ pairing ok salts.digestBound⟩

end DeviceBinding.AcceptedTranscript.FourWallet.Parameters

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousTwoEnrollmentIssuance
import DeviceBinding.FourWalletIssuance

/-! # The registered issuer returns the wallet's exact signature and logs the raw vector -/

namespace DeviceBinding.AcceptedTranscript.FourWallet

open AnonymousEnrollment CanonicalFourSlot OracleComp OracleSpec Socket

variable (d : {s : P256Scalar // s ≠ 0})
variable {setup : BbsIssuerSetup 6} (key : ConfiguredBbsSigningKey setup)
variable (exponent : (Fin 6 → BLSScalar) → BLSScalar)

local notation "I" => configuredCoreIssuer setup key exponent
local notation "w" => credential d setup.generators key.domain key.scalar (exponent (messages d))

/-- The guarded signer uses the configured secret key and domain on the
decoded raw vector. No signing success or signature equation is assumed. -/
theorem issue_credential (he : exponent (messages d) ≠ 0)
    (denom : key.scalar + exponent (messages d) ≠ 0)
    (numerator : Bm setup.generators key.domain (messages d) ≠ 0) :
    policy.issue I () (rawMessages d) = some ((w).signaturePoint, (w).signatureExponent) ∧
    SigEq setup.generators key.domain key.scalar (w).messages (w).signaturePoint (w).signatureExponent := by
  have nonzero : key.scalar ≠ 0 := by
    intro zero
    exact key.nonidentity (by rw [zero, zero_smul]; rfl)
  refine ⟨?_, credential_signature d setup.generators key.domain key.scalar _ denom numerator⟩
  apply (policy.issue_some I () (rawMessages d) _).mpr
  refine ⟨raw_admitted d, ?_⟩
  rw [raw_encode]
  exact (checkedBbsSign_success setup.generators key.domain key.scalar (exponent (messages d))
    (messages d) nonzero he denom numerator).1

/-- A phase-one issuance query returns the wallet signature, preserves
the entire random-oracle cache and prepends the exact original bytes. -/
theorem phase1_credential {H Chal : Type} [DecidableEq H] [SampleableType Chal]
    (he : exponent (messages d) ≠ 0) (denom : key.scalar + exponent (messages d) ≠ 0)
    (numerator : Bm setup.generators key.domain (messages d) ≠ 0)
    (cache : Cache H Chal) (log : List (Fin 6 → RawIssuerMessage)) :
    (simulateQ (phase1Impl (H := H) (Chal := Chal) (policy.issue I ()))
      ((Phase1Spec H Chal BLSScalar BlsG1 RawIssuerMessage 6).query (.inr (rawMessages d)))).run
        (cache, log) =
      pure (some ((w).signaturePoint, (w).signatureExponent), cache, rawMessages d :: log) := by
  have signed := (issue_credential d key exponent he denom numerator).1
  simp only [simulateQ_spec_query, phase1Impl, signed]
  rfl

/-- The wallet signature satisfies the BBS pairing equation under the
public point of the same signing key. -/
theorem credential_pairing {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (denom : key.scalar + exponent (messages d) ≠ 0)
    (numerator : Bm setup.generators key.domain (messages d) ≠ 0) :
    pairing (w).signaturePoint (key.publicKey.point + (w).signatureExponent • setup.bp2) =
      pairing (Bm setup.generators key.domain (w).messages) setup.bp2 := by
  have sig : SigEq setup.generators key.domain key.scalar (w).messages (w).signaturePoint (w).signatureExponent :=
    credential_signature d setup.generators key.domain key.scalar _ denom numerator
  change pairing (w).signaturePoint (key.scalar • setup.bp2 + (w).signatureExponent • setup.bp2) = _
  rw [← add_smul, ← sig.2, map_smul, map_smul]
  rfl

end DeviceBinding.AcceptedTranscript.FourWallet

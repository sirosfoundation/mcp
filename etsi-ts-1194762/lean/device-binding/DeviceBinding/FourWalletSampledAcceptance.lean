-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.FourWalletSampledRegistration
import DeviceBinding.G9SampledUniform

/-! # Honest use of a freshly registered issuer
The signability and retry conditions are local to the actual sampled
domain and request. The proof does not condition key generation on success.
-/

namespace DeviceBinding.AcceptedTranscript.FourWallet.Parameters
open G1 G2 Socket OracleComp OracleSpec ENNReal CanonicalFourSlot G9

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable (p : Parameters) (n : Nonce)

local notation "B" => p.base policy.readDisclosed n
local notation "Setup" => BbsEphRequest.issuerSetup B p.bp₂
local notation "Sec" => ConfiguredBbsSigningKey Setup


variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (d : {s : P256Scalar // s ≠ 0})
  (e : BLSScalar → BLSScalar → (Fin 6 → BLSScalar) → BLSScalar)

theorem issuedAtSample (gen : ProbComp Sec) (a : Sec) (m : Nonce)
    (ok : (replaceIssuer p n a).Signable d (e a.scalar a.domain (messages d)))
    (salts : FourWalletRetry.FrameSaltFibres
      ((replaceIssuer p n a).context policy.readDisclosed m) p.digest) :
    let q := replaceIssuer p n a
    let ctx := q.context policy.readDisclosed m
    let params := q.publicData policy.readDisclosed m
    let w := credential d p.gen a.domain a.scalar (e a.scalar a.domain (messages d))
    let run := params.wallet w >>= verifyWalletObservation ctx p.bp₂ p.digest pairing
    atNonce (Indexed.install B p.bp₂ (requestAt p n) a.publicKey) m.val = q.base policy.readDisclosed m ∧
    policy.issue ((Setup).issuerModel gen id (fun b => Sampled.guardedSign b e)) a (rawMessages d) =
      some (w.signaturePoint,w.signatureExponent) ∧
    params.admitted w a.scalar ∧
    (0 < Pr{let b ← run}[b = true]) ∧
    (Pr{let b ← run}[b = false] ≤ (2 ^ 123 : ℝ≥0∞)⁻¹) := by
  obtain ⟨issued,admitted,positive,loss,_⟩ :=
    (replaceIssuer p n a).issuedWalletOnFrames m d (e a.scalar a.domain) pairing ok salts
  exact ⟨(registered_sample p n a m).1,issued,admitted,positive,loss⟩

end DeviceBinding.AcceptedTranscript.FourWallet.Parameters

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1SeparatePAWallet
import DeviceBinding.FourWalletEndpoint

/-! # The registered six-message credential with separate PA challenges

The success statement allows pre-existing table entries. The numerical
failure bound starts with an empty logical mixed table.
-/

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
local notation "ctx" => p.context policy.readDisclosed n
local notation "w" => credential d p.gen p.domain p.x (exponent (messages d))

/-- The selected four-entry layout has independent SM and PA challenges.
Every successful byte return verifies, regardless of earlier table entries. -/
theorem separatePA_success (ok : p.Signable d (exponent (messages d)))
    (start finish : SeparateTable 4 (base₆).transfer) (env : Octets) (input : ByteArray)
    (returned : (some (env,input),finish) ∈ support ((pub).separateWalletAfter start w)) :
    (verifyHonestWire (base := base₆) (date := date) (pm := p.pm)
      p.digest pairing p.bp₂
      (deviceSignatureRepresentative ∘ p.digest) (ctx).request env input).run finish =
      pure (true,finish) := by
  have empty : (ctx).disclosedBytes = [] := rfl
  exact (pub).separateWallet_success w p.x pairing (by rw [empty]; simp)
    (p.admitted _ _ _ _ ok) (p.registered _ _ _ _) start finish env input returned

theorem separatePA_failure_le
    (ok : p.Signable d (exponent (messages d)))
    (salts : FourWalletRetry.DigestBound (ctx) p.digest) :
    Pr{let b ← ((pub).separateWallet w >>= verifySeparateObservation (ctx) p.bp₂ p.digest pairing)}[b = false] ≤
      (2 ^ 123 : ℝ≥0∞)⁻¹ := by
  have empty : (ctx).disclosedBytes = [] := rfl
  refine ((pub).separateWalletCompleteness w p.x pairing (by rw [empty]; simp)
    (p.admitted _ _ _ _ ok) FourWalletRetry.budget (fun _ => FourWalletRetry.signerTail)
    (p.registered _ _ _ _) (fun r clean => FourWalletRetry.retry _ _ r _ clean rfl salts)
    (fun r _ => FourWalletRetry.holder_budget _ _ r _ rfl rfl)).trans ?_
  simpa only [Nat.cast_ofNat] using FourWalletRetry.total_le

/-- Raw issuance, admission and a non-vacuous fresh-table bound for that
credential. The only salt count needed is on frames for this request. -/
theorem issuedSeparatePA
    (ok : p.Signable d (exponent (messages d)))
    (salts : FourWalletRetry.FrameSaltFibres (ctx) p.digest) :
    let holder := w
    let run := (pub).separateWallet holder >>= verifySeparateObservation (ctx) p.bp₂ p.digest pairing
    policy.issue (configuredCoreIssuer _ (p.signingKey n) exponent) () (rawMessages d) =
      some (holder.signaturePoint, holder.signatureExponent) ∧
    (pub).admitted holder p.x ∧
    (0 < Pr{let b ← run}[b = true]) ∧
    (Pr{let b ← run}[b = false] ≤ (2 ^ 123 : ℝ≥0∞)⁻¹) := by
  have bound := p.separatePA_failure_le n d exponent pairing ok salts.digestBound
  refine ⟨(issue_credential d (p.signingKey n) exponent ok.exponent ok.denominator ok.point).1,
    p.admitted _ _ _ _ ok, ?_, bound⟩
  let check := (pub).separateWallet w >>= verifySeparateObservation (ctx) p.bp₂ p.digest pairing
  have h := prEvent_eq_prEvent_and_add_prEvent_and_not check (fun _ => True) (· = false)
  have both : Pr{let b ← check}[b = false] + Pr{let b ← check}[b = true] = 1 := by simpa using h.symm
  by_contra! hz
  change Pr{let b ← check}[b = true] ≤ 0 at hz
  rw [nonpos_iff_eq_zero.mp hz, add_zero] at both
  exact (ne_of_lt (lt_of_le_of_lt bound (by norm_num))) both

end DeviceBinding.AcceptedTranscript.FourWallet.Parameters

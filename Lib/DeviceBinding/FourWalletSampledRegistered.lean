-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9SampledRegistered
import DeviceBinding.G9IndexedBudget
import DeviceBinding.G9SampledUniform
import DeviceBinding.FourWalletSampledRegistration

/-! # Sampled-issuer recovery for the six-message shared-bit profile

Sample the scalar uniformly before issuance. The issuer uses the registered
scalar and domain in guarded BBS signing, with the exponent callback left
explicit. The wallet sees the public instance. The fresh verifier nonce
overrides the template nonce. These are logical mixed-oracle games. -/

namespace DeviceBinding.AcceptedTranscript.FourWallet.Parameters
open Star Rewinding Socket OracleComp OracleSpec ENNReal CanonicalFourSlot G9

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable (p : Parameters) (n : Nonce)

local notation "B" => p.base policy.readDisclosed n
local notation "Setup" => BbsEphRequest.issuerSetup B p.bp₂
local notation "Sec" => ConfiguredBbsSigningKey Setup

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (nondegenerate : ∀ a : BlsG1, pairing a p.bp₂ = 0 → a = 0)
  (total : Sampled.TotalDomain ((p.base policy.readDisclosed n).issuerSetup p.bp₂))
  (e : BLSScalar → BLSScalar → (Fin 6 → BLSScalar) → BLSScalar)

local notation "Pub" => ConfiguredBbsPublicKey Setup
local notation "Answer" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "Hash" => (deviceSignatureRepresentative ∘ p.digest)
local notation "Gen" => Sampled.uniformIssuer Setup p.bp_ne total
local notation "Sign" => (fun a : Sec => Sampled.guardedSign a e)
variable (A : (key : ConfiguredBbsPublicKey ((p.base policy.readDisclosed n).issuerSetup p.bp₂)) →
    UnfAdv Key (MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc)
      BLSScalar BlsG1 RawIssuerMessage (Fin (2 ^ 256))
      (RegisteredWireOutput (Indexed.install (p.base policy.readDisclosed n) p.bp₂ (requestAt p n) key) date p.pm p.digest)
      (ConfiguredBbsPublicKey ((p.base policy.readDisclosed n).issuerSetup p.bp₂)) 6) (q₁ q₂ : Nat)
local notation "Tr" => Indexed.branch (profile := Profile.sharedBit) (Nonce := Fin (2^256)) B date p.pm p.digest pairing p.bp₂ (requestAt p n) Hash (fun a : Sec => a) Sign
  nondegenerate policy recoveryNonce A q₂
local notation "Budget" => Indexed.registeredSum (profile := Profile.sharedBit) (Nonce := Fin (2^256)) B date p.pm p.digest pairing p.bp₂ (requestAt p n) Hash
  Gen (fun a : Sec => a) Sign nondegenerate policy A q₂

local notation "Registered" => Indexed.RegisteredReturn (profile := Profile.sharedBit) (Nonce := Fin (2^256)) B date p.pm p.digest pairing p.bp₂ (requestAt p n) Hash (fun a : Sec => a) Sign
  nondegenerate policy recoveryNonce A q₂

theorem sampledRegisteredRecovery
    (hq₁ : ∀ (pk vk : Pub), IsQueryBoundP ((A pk).phase1 vk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ (pk : Pub) st nonce, IsQueryBoundP ((A pk).phase2 st nonce) (· matches .inr _) q₂) :
    (∀ obs : Pub → Prop,
      Pr{let z ← Sampled.Trial.joint Gen Tr}[obs z.1.1.publicKey ∧ (Tr z.1.1).accepted z.1.2] =
        Pr{let z ← (Gen >>= fun a => Prod.mk a.publicKey <$> (Tr a).original)}[
          obs z.1 ∧ z.2 = true]) ∧
    Pr{let z ← Sampled.Trial.joint Gen Tr}[
      (Tr z.1.1).accepted z.1.2 ∧ ¬ Registered z.1.1 z.1.2] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card (Fin (2 ^ 256)) +
      ((q₂ + 8) * fourEll Profile.sharedBit 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer + Budget ∧
    expRuns (Sampled.Trial.joint Gen Tr) ≤ (q₂ : ℝ≥0∞) + 9 :=
  Indexed.sampledRegisteredRecovery (profile := Profile.sharedBit) (Nonce := Fin (2^256)) B date p.pm p.digest pairing p.bp₂ (requestAt p n) Hash Gen (fun a : Sec => a) Sign
    nondegenerate policy recoveryNonce A q₁ q₂ (fun pk => by simp [requestAt,request]; decide) recoveryNonce_injective rfl
    (seedChecks B p.pm rfl rfl) (deviceChecks B rfl (fun _ => rfl) rfl)
    (fun pk vk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk vk))
    (fun pk st nonce => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ pk st nonce))

end DeviceBinding.AcceptedTranscript.FourWallet.Parameters

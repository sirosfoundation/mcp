-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9RegisteredReturn

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Indexed
open Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! The retained issuer, a successful signing call on the same raw record,
and the public pairing equation for the extracted BBS authentication.
This does not identify its signature with an issuer response. -/

open FirstAccepting
variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
  (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
  (digest : ByteArray → BindingDigest)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
  (requestAt : ConfiguredBbsPublicKey (base.issuerSetup bp2) → AnnexPresentationRequest)
  {profile : Profile} (messageHash : ByteArray → P256Scalar)
  {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
  (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
  (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
  {Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
  (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "Pub" => ConfiguredBbsPublicKey (base.issuerSetup bp2)
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

variable (A : Client base date pm digest bp2 requestAt profile Nonce) (q₁ q₂ : Nat)

local notation "Tr" => branch base date pm digest pairing bp2 requestAt messageHash key sign nondegenerate
  policy encodeNonce A q₂

local notation "Budget" => registeredSum base date pm digest pairing bp2 requestAt messageHash
  keyGen key sign nondegenerate policy A q₂

theorem sampledRegisteredRecovery
    (audience : ∀ pk, (requestAt pk).audience.length < 256 ^ 4)
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (hq₁ : ∀ pk vk, IsQueryBoundP ((A pk).phase1 vk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ pk st n, IsQueryBoundP ((A pk).phase2 st n) (· matches .inr _) q₂) :
    (∀ obs : Pub → Prop,
      Pr{let r ← Trial.joint keyGen Tr}[obs (key r.1.1).publicKey ∧ (Tr r.1.1).accepted r.1.2] =
        Pr{let r ← (keyGen >>= fun a => Prod.mk (key a).publicKey <$> (Tr a).original)}[
          obs r.1 ∧ r.2 = true]) ∧
    Pr{let r ← Trial.joint keyGen Tr}[(Tr r.1.1).accepted r.1.2 ∧ ¬ RegisteredReturn
      base date pm digest pairing bp2 requestAt messageHash key sign nondegenerate
        policy encodeNonce A q₂ r.1.1 r.1.2] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer + Budget ∧
    expRuns (Trial.joint keyGen Tr) ≤ (q₂ : ℝ≥0∞) + 9 := by
  obtain ⟨eq,fail,cost⟩ := sampledPublicRecovery base date pm digest pairing bp2 requestAt messageHash
    keyGen key sign nondegenerate policy encodeNonce A q₁ q₂ injectiveNonce checkedMap
    seedChecks deviceChecks hq₁ hq₂
  refine ⟨eq,le_trans (prEvent_mono _ _ _ ?_) fail,cost⟩
  intro z h
  exact ⟨h.1,fun v => h.2 (registeredReturn base date pm digest pairing bp2 requestAt messageHash
    key sign nondegenerate policy encodeNonce A q₂ z.1.1 z.1.2 (audience _) h.1 v)⟩

end DeviceBinding.AcceptedTranscript.G9.Indexed

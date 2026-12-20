-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9ExactTrial
import DeviceBinding.G9IndexedRequest

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Indexed
open Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! # Sample an issuer and install its public registration in the G9 game

The wallet family is selected by the public key. The sampled key is
private to the challenger. Registration recomputes the point, canonical key bytes and request
context from the public key. The nonce remains after issuance. -/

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

abbrev Client (profile : Profile) (Nonce : Type) :=
  (pk : Pub) → UnfAdv Key (MixedChallenge profile limbs base.transfer.reps base.transfer.bc)
    BLSScalar BlsG1 RawIssuerMessage Nonce
    (RegisteredWireOutput (install base bp2 requestAt pk) date pm digest) Pub L

variable (A : Client base date pm digest bp2 requestAt profile Nonce) (q₁ q₂ : Nat)

noncomputable def branch (a : K) : Trial :=
  exactTrial (install base bp2 requestAt (key a).publicKey) date pm digest pairing bp2 messageHash
    (pure a) key sign (key a).publicKey rfl nondegenerate policy encodeNonce (A (key a).publicKey) q₂

local notation "Tr" => branch base date pm digest pairing bp2 requestAt messageHash key sign nondegenerate
  policy encodeNonce A q₂

theorem sampledFourEntry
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
    Pr{let r ← Trial.joint keyGen Tr}[(Tr r.1.1).accepted r.1.2 ∧ ¬ (Tr r.1.1).certified r.1.2] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer + Trial.average keyGen (fun a => (Tr a).terms) ∧
    expRuns (Trial.joint keyGen Tr) ≤ (q₂ : ℝ≥0∞) + 9 := by
  have branchOK := fun a => exactTrial_bound (install base bp2 requestAt (key a).publicKey)
    date pm digest pairing bp2 messageHash (pure a) key sign (key a).publicKey rfl nondegenerate
    policy encodeNonce injectiveNonce checkedMap seedChecks deviceChecks (A (key a).publicKey) q₁ q₂
    (hq₁ _) (hq₂ _)
  obtain ⟨eq,loss,cost⟩ := Trial.combine keyGen Tr
    ((4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
      ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer) ((q₂ : ℝ≥0∞) + 9) branchOK
  refine ⟨fun obs => ?_,loss,cost⟩
  rw [eq (fun a => obs (key a).publicKey)]
  let : MeasurableSpace K := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete,prEvent_bind_eq_lintegral_of_discrete]
  apply lintegral_congr
  intro a
  rw [prEvent_map,prEvent_map]

end DeviceBinding.AcceptedTranscript.G9.Indexed

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9IndexedEndpoint
import DeviceBinding.G9Witnessed

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Indexed
open Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! # Public verification and actual issuance for the outer key draw
The outer and retained issuer coincide on support, even when two separate
key samples would yield identical public keys. -/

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


def Accounted (a : K) (z : (Tr a).Observation) : Prop :=
  RecoveryObservation.issuerKey z = a ∧
  Witnessed (profile := profile) (install base bp2 requestAt (key a).publicKey)
    date pm digest pairing bp2 messageHash (pure a) key sign (key a).publicKey rfl
    nondegenerate policy encodeNonce z

local notation "Got" => Accounted base date pm digest pairing bp2 requestAt messageHash
  key sign nondegenerate policy encodeNonce A q₂

omit [Fintype Nonce] in
theorem branch_accounted (hq₁ : ∀ pk vk, IsQueryBoundP ((A pk).phase1 vk) (· matches .inl (.inr _)) q₁)
    (a : K) (z : (Tr a).Observation × ℕ) (hz : z ∈ support (Tr a).extraction) :
    Got a z.1 ↔ (Tr a).certified z.1 := by
  have actual := (extraction_issued (install base bp2 requestAt (key a).publicKey)
    date pm digest pairing bp2 messageHash (pure a) key sign (key a).publicKey rfl nondegenerate
    policy (A (key a).publicKey) q₁ q₂ (hq₁ _) hz).1
  rw [support_pure,Set.mem_singleton_iff] at actual
  refine (and_iff_right actual).trans ?_
  exact witnessed_iff (install base bp2 requestAt (key a).publicKey)
    date pm digest pairing bp2 messageHash (pure a) key sign (key a).publicKey rfl nondegenerate
    policy encodeNonce (A (key a).publicKey) q₁ q₂ (hq₁ _) hz

omit [Fintype Nonce] in
theorem accounted_iff (hq₁ : ∀ pk vk, IsQueryBoundP ((A pk).phase1 vk) (· matches .inl (.inr _)) q₁)
    {r} (hz : r ∈ support (Trial.joint keyGen Tr)) :
    Got r.1.1 r.1.2 ↔ (Tr r.1.1).certified r.1.2 := by
  rw [Trial.joint,mem_support_bind_iff] at hz
  obtain ⟨a,_,result⟩ := hz
  rw [support_map] at result
  obtain ⟨z,chosen,rfl⟩ := result
  exact branch_accounted base date pm digest pairing bp2 requestAt messageHash
    key sign nondegenerate policy encodeNonce A q₁ q₂ hq₁ a z chosen

end DeviceBinding.AcceptedTranscript.G9.Indexed

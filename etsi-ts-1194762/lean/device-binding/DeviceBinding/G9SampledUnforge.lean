-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9LogExplains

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

local notation "View" => IndexedView (Nonce := Nonce) (profile := profile) base date pm digest bp2 requestAt key


def Unexplained (r : Σ a, View a) : Prop :=
  let b := install base bp2 requestAt (key r.1).publicKey
  let pk := (key r.1).publicKey
  realLayoutOriginalAccepted (profile := profile) b date pm digest pairing bp2
    messageHash (pure r.1) key sign pk rfl nondegenerate encodeNonce r.2.1 r.2.2.2.1 r.2.2.2.2 ∧
  ¬ LogExplains (profile := profile) b date pm digest pairing bp2 messageHash
    (pure r.1) key sign pk rfl nondegenerate policy r.2.1 r.2.2.1 r.2.2.2.2

theorem sampledUnforge
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (hq₁ : ∀ pk vk, IsQueryBoundP ((A pk).phase1 vk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ pk st n, IsQueryBoundP ((A pk).phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← registeredOriginal base date pm digest pairing bp2 requestAt keyGen key sign policy A}[
      Unexplained base date pm digest pairing bp2 requestAt messageHash key sign nondegenerate
        policy encodeNonce z] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer + Budget := by
  have law := registeredOriginal_law base date pm digest pairing bp2 requestAt messageHash keyGen
    key sign nondegenerate policy encodeNonce A q₂ hq₂
  rw [← law.prEvent_eq,prEvent_map]
  have miss := (sampledPublicRecovery base date pm digest pairing bp2 requestAt messageHash
    keyGen key sign nondegenerate policy encodeNonce A q₁ q₂ injectiveNonce checkedMap
    seedChecks deviceChecks hq₁ hq₂).2.1
  refine le_trans (prEvent_mono _ _ _ ?_) miss
  intro z h
  refine ⟨h.1,fun v => h.2 ?_⟩
  exact witnessed_log (profile := profile) (install base bp2 requestAt (key z.1.1).publicKey)
    date pm digest pairing bp2 messageHash (pure z.1.1) key sign (key z.1.1).publicKey rfl
    nondegenerate policy encodeNonce z.1.2 v.2

end DeviceBinding.AcceptedTranscript.G9.Indexed

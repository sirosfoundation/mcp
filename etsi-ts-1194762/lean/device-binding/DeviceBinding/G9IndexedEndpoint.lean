-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9IndexedClients
import DeviceBinding.G9IndexedLocal
import DeviceBinding.G9SampledSum

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Indexed
open Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! # Joint recovery with a publicly selected registered issuer

The outer draw determines the issuer, entire request context and wallet.
The five families are ordinary issuer games and sampled local trials.
This logical four-entry result does not move issuance past the nonce. -/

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

local notation "I" => BbsIssuerSetup.issuerModel (base.issuerSetup bp2) keyGen key sign
local notation "Forge" => forgeProgram base date pm digest pairing bp2 requestAt messageHash keyGen key sign
  nondegenerate policy A q₂
local notation "Report" => keyProgram base date pm digest pairing bp2 requestAt messageHash keyGen key sign
  nondegenerate policy A q₂
local notation "Rel" => relationTrial base date pm digest pairing bp2 requestAt messageHash key sign
  nondegenerate policy A q₂
local notation "Enc" => collisionTrial base date pm digest pairing bp2 requestAt messageHash key sign
  nondegenerate policy A q₂
local notation "Brk" => pluginTrial base date pm digest pairing bp2 requestAt messageHash key sign
  nondegenerate policy A q₂

noncomputable def registeredSum :=
  sumGames I base.generators Forge Report Rel Enc (fun p a => Brk a p)

local notation "Budget" => registeredSum base date pm digest pairing bp2 requestAt messageHash
  keyGen key sign nondegenerate policy A q₂

omit [Fintype Nonce] in
theorem registeredSum_eq : Trial.average keyGen (fun a => (Tr a).terms) = Budget := by
  refine sumGames_eq I base.generators Forge Report Rel Enc (fun p a => Brk a p) _ (fun a => ?_)
  refine (registered_local_terms base date pm digest pairing bp2 requestAt messageHash key sign
    nondegenerate policy encodeNonce A q₂ a).trans ?_
  simp only [forgeExp,keyExp,Trial.fixed,BbsIssuerSetup.issuerModel]
  rfl

theorem sampledJointRecovery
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
        Fintype.card Answer + Budget ∧
    expRuns (Trial.joint keyGen Tr) ≤ (q₂ : ℝ≥0∞) + 9 := by
  rw [← registeredSum_eq base date pm digest pairing bp2 requestAt messageHash keyGen key sign
    nondegenerate policy encodeNonce A q₂]
  exact sampledFourEntry base date pm digest pairing bp2 requestAt messageHash keyGen key sign
    nondegenerate policy encodeNonce A q₁ q₂ injectiveNonce checkedMap seedChecks deviceChecks hq₁ hq₂

end DeviceBinding.AcceptedTranscript.G9.Indexed

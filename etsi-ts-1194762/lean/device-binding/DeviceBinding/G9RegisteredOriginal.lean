-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9SampledRegistered
import DeviceBinding.G9FirstAcceptingUnforge

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Indexed
open Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! The exact original joint experiment is recovered by discarding only
the certificate and cost, including on trials that reject. The index
determines the public parameters for decoding the original. -/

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


abbrev IndexedView (a : K) :=
  K × List (Fin L → RawIssuerMessage) × Nonce ×
  RegisteredWireOutput (install base bp2 requestAt (key a).publicKey) date pm digest ×
  (Fin 4 → MixedChallenge profile limbs base.transfer.reps base.transfer.bc)

local notation "View" => IndexedView (Nonce := Nonce) (profile := profile) base date pm digest bp2 requestAt key

def forget (r : (Σ a, (Tr a).Observation) × ℕ) : Σ a, View a :=
  ⟨r.1.1,RecoveryObservation.issuerKey r.1.2, RecoveryObservation.issuances r.1.2,
    RecoveryObservation.nonce r.1.2, RecoveryObservation.original r.1.2⟩

noncomputable def registeredOriginal : ProbComp (Σ a, View a) := do
  let a ← keyGen
  Sigma.mk a <$> originalTrace (profile := profile) (install base bp2 requestAt (key a).publicKey)
    date pm digest pairing bp2 (pure a) key sign policy (A (key a).publicKey)

omit [Fintype Nonce] in
theorem registeredOriginal_law
    (hq₂ : ∀ pk st n, IsQueryBoundP ((A pk).phase2 st n) (· matches .inr _) q₂) :
    forget base date pm digest pairing bp2 requestAt messageHash key sign nondegenerate
      policy encodeNonce A q₂ <$> Trial.joint keyGen Tr =ᵈ
      registeredOriginal base date pm digest pairing bp2 requestAt keyGen key sign policy A := by
  simp only [Trial.joint,registeredOriginal,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  intro a
  have branchLaw := firstAccepting_originalTrace (install base bp2 requestAt (key a).publicKey)
    date pm digest pairing bp2 messageHash (pure a) key sign (key a).publicKey rfl
    nondegenerate policy (A (key a).publicKey) q₂ (hq₂ _)
  have both := EvalDistEq.map branchLaw (Sigma.mk (β := View) a)
  erw [Functor.map_map] at both
  exact both

end DeviceBinding.AcceptedTranscript.G9.Indexed

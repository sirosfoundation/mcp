-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9IndexedClients
import Socket.Credential.BbsGame
import Socket.Credential.Budget

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Indexed
open Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! # Signing queries in the two registered issuer reductions

The two clients have separate experiments. Each forwards at most the
wallet's issuance-call budget. The bound is valid for any public input
and does not count the cost of the local verification computations. -/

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

section Program
variable (pk : ConfiguredBbsPublicKey (base.issuerSetup bp2))
local notation "installed" => (install base bp2 requestAt pk)
local notation "Output" => RegisteredWireOutput installed date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

local notation "R" => originalScalarReads installed date pm digest
local notation "V" => registeredScalarPorts installed pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort installed O
local notation "C" => runtimeBbsCorePort installed pairing bp2 O W keyGen key sign pk rfl nondegenerate
local notation "P" => registeredPlugins installed pairing bp2 O W date pm R
local notation "X" => socket (profile := profile) (deviceCodec installed) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P
local notation "Disclosed" => runtimeRawDisclosed installed O policy
local notation "Decorate" => decorateOriginalUnforgeAdv (keys (deviceCodec installed) V D)

local notation "Y" => Credential.Bbs.adapter X policy.encode policy.admits (Disclosed ∘ Prod.fst)

omit [Fintype Nonce] in
theorem issuer_calls (s : ℕ)
    (budget : IsQueryBoundP ((A pk).phase1 pk) (fun q => q.isRight = true) s) :
    IsQueryBoundP
      (forgeProgram base date pm digest pairing bp2 requestAt messageHash keyGen key sign nondegenerate policy A q₂ pk)
      (fun q => q.isRight = true) s ∧
    IsQueryBoundP
      (keyProgram base date pm digest pairing bp2 requestAt messageHash keyGen key sign nondegenerate policy A q₂ pk)
      (fun q => q.isRight = true) s := by
  have b := (Y).forwarded_budget (Decorate (A pk)) (q₂+4) pk s budget
  simp only [forgeProgram,keyProgram,rForgeFA,rKeyFA,isQueryBoundP_map_iff]
  have same : Credential.Issuance.forward (H := Key) (Chal := Answer) (A := BlsG1)
      (B := BLSScalar) policy.encode policy.admits = phase1Fwd policy.encode policy.admits := by
    funext j
    rcases j with h | M <;> rfl
  have law : (Y).forwarded (Decorate (A pk)) (q₂+4) pk =
      forwarded X policy.encode policy.admits (Decorate (A pk)) (q₂+4) pk := by
    unfold Credential.Pair.forwarded forwarded
    erw [← same]
    rfl
  rw [law] at b
  exact ⟨b,b⟩

end Program
end DeviceBinding.AcceptedTranscript.G9.Indexed

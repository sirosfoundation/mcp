-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9IssuedDevice
import DeviceBinding.G9WireOutput
import DeviceBinding.G9RealLayoutUnforge
import DeviceBinding.CanonicalFourOriginalUnforge

/-! # Four-entry presentation unforgeability on one registered presentation

The date and polynomial pseudonym proofs are read from the same raw presentation
as the BBS and EPH proofs. The accepted presentation is compared to the full
pre-nonce log of successful raw issuances. This corollary uses the logical
mixed-challenge random oracle and the registered issuance handlers. -/

namespace DeviceBinding.AcceptedTranscript.G9
open OracleComp OracleSpec Star Socket CanonicalFourSlot

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable (digest : ByteArray → BindingDigest)
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

/-- The two scalar readers obtain the points and nonce from the original BBS/EPH output. -/
def originalScalarReads : RuntimeScalarReads date pm (runtimeCorePoints base O) (fun o => (O o).1) where
  dateStatement o := o.scalarResult.dateStatement
  dateProof o := o.scalarResult.dateProof
  pseudonymStatement o := o.scalarResult.pseudonymStatement
  pseudonymProof o := o.scalarResult.pseudonymProof
  dateWired o := by
    obtain ⟨_, _, _, _, _, _, _, _, h, _, _, _, _, _⟩ := readOriginalScalarPlugins_spec o.scalarRead
    exact h
  pseudonymWired o := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h, _, _, _, _⟩ := readOriginalScalarPlugins_spec o.scalarRead
    exact h
  dateNonce o := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := readOriginalScalarPlugins_spec o.scalarRead
    exact (congrArg bytes h).trans (bytes_octets _)
  pseudonymNonce o := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := readOriginalScalarPlugins_spec o.scalarRead
    exact (congrArg bytes h).trans (bytes_octets _)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile} (messageHash : ByteArray → P256Scalar)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "R" => originalScalarReads base date pm digest
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort base O
local notation "C" => runtimeBbsCorePort base pairing bp2 O W keyGen key sign issuer point nondegenerate
local notation "P" => registeredPlugins base pairing bp2 O W date pm R
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc

/-- The device signature attached to a satisfying successful issuance verifies on
the retained message under the device key whose limbs that very vector contains. -/
theorem realLayoutIssuedDevice (o : Output) (answers : Fin 4 → Answer)
    (M : Fin L → RawIssuerMessage) {Q : P256Point} (reg : DeviceEnrollment base.transfer.bx Q)
    (satisfies : Sat (socket (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
      base.pedersen tomGT tomHT (fun _ => true) C P) policy.encode
        (runtimeRawDisclosed base O policy ∘ Prod.fst) M (o, answers))
    (limbsMatch : List.ofFn (fun j => (policy.encode (M (base.layout.layout.limbsSignedIndex j))).val) =
      reg.issuedLimbs) :
    let _ := p256ScalarModule p256_order_annihilates
    ∃ r s, SignatureValid p256XModOrder p256Generator Q
      (messageHash o.output.retained.retained.2.statement.val) r s := by
  refine sat_issued_device_signature D V messageHash base.pedersen tomGT tomHT (fun _ => true)
    C P policy.encode M (runtimeRawDisclosed base O policy ∘ Prod.fst) (o, answers)
    base.layout.layout.limbsSignedIndex reg satisfies (by exact List.length_ofFn) ?_ limbsMatch
  intro j
  change (List.ofFn base.layout.layout.indexes)[(base.layout.layout.position j).val] = _
  simpa only [List.getElem_ofFn] using base.layout.layout.atPosition j

/-- Acceptance of the four original registered entries without a single satisfying
successful issuance is bounded by the named native ROM reductions. -/
theorem realLayoutRomUnforgeability
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx
      (List.ofFn fun j => (policy.encode (M (base.layout.layout.limbsSignedIndex j))).val))
    (A : UnfAdv Key Answer BLSScalar BlsG1 RawIssuerMessage Nonce Output (ConfiguredBbsPublicKey (base.issuerSetup bp2)) L)
    (q₁ q₂ : Nat) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (fourSlotOriginalRawUnforgeExp (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen
      tomGT tomHT (fun _ => true) C P policy encodeNonce
      (registeredSlotNonce base pairing bp2 O W date pm R) (runtimeRawDisclosed base O policy) A) ≤
    fourSlotRawUnforgeBound (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen
      tomGT tomHT (fun _ => true) C P policy (runtimeRawDisclosed base O policy)
      (decorateOriginalUnforgeAdv (keys (deviceCodec base) V D) A) q₁ (q₂ + 4) :=
  registeredPortsOriginalRomUnforgeability base pairing bp2 O W date pm R messageHash (fun _ => true)
    keyGen key sign issuer point nondegenerate policy encodeNonce injectiveNonce checkedMap
    seedChecks deviceChecks A q₁ q₂ hq₁ hq₂

end DeviceBinding.AcceptedTranscript.G9

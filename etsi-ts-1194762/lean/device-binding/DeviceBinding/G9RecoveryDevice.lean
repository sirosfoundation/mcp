-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9OriginalUnforge
import DeviceBinding.G9RecoveryCertificate

/-! # The signature returned by the fourth slot, checked against the selected record. -/

namespace DeviceBinding.AcceptedTranscript.G9
open OracleComp OracleSpec Star Socket CanonicalFourSlot

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable (digest : ByteArray → BindingDigest)
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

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

local notation "S" => setting (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true)
local notation "X" => socket (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P

/-- Fourth-slot return, canonical key from the matched raw issuance, exact retained
message and the verification point fixed by the original first message. -/
theorem realLayoutRecoveredDevice (o : Output × (Fin 4 → Answer))
    (siblings : (i : Fin 4) → Proof (profile := profile) (deviceCodec base) V i)
    (M : Fin L → RawIssuerMessage) (ops : DeviceOpenings) (sig : Signing.Signature P256Scalar)
    (pairs : CompatPairs S (X).slot o siblings)
    (returned : selectedDeviceResult D V p256_order_annihilates messageHash base.pedersen
      tomGT tomHT (fun _ => true) C P o siblings = .inl (ops, sig))
    (wired : ops.map (fun x => some x.1) = ((X).wire 2 o).map
      (fun b => (((X).cidx ((S).stmt 0 o))[b]?).map (fun i => policy.encode (M i))))
    (encoded : IsDeviceEncoding base.transfer.bx
      (List.ofFn fun j => (policy.encode (M (base.layout.layout.limbsSignedIndex j))).val)) :
    let _ := p256ScalarModule p256_order_annihilates
    let h := messageHash o.1.output.retained.retained.2.statement.val
    ∃ Q : P256Point, Q ≠ 0 ∧ p256CanonicalCoordinates Q = some (keyXY base.transfer.bx
      (List.ofFn fun j => (policy.encode (M (base.layout.layout.limbsSignedIndex j))).val)) ∧
      SignatureValid p256XModOrder p256Generator Q h sig.1 sig.2 ∧
      (h / sig.2) • p256Generator + (sig.1 / sig.2) • Q = (signingTarget D o.1).presentedK := by
  let _ := p256ScalarModule p256_order_annihilates
  have scalars := congrArg (List.filterMap id) wired
  change _ = (List.map (fun b => ((List.ofFn base.layout.layout.indexes)[b]?).map
    (fun i => policy.encode (M i))) (List.ofFn fun j => (base.layout.layout.position j).val)).filterMap id at scalars
  simp only [List.filterMap_map, Function.comp_def, id_eq,
    wire_issuedValues, base.layout.layout.atPosition] at scalars
  have packed : ops.filterMap (fun x => some x.1) = ops.map Prod.fst := by
    exact congrFun (List.filterMap_eq_map (f := Prod.fst)) ops
  rw [packed] at scalars
  have values := congrArg (List.map (fun x : BLSScalar => x.val)) scalars
  simp only [List.map_map, List.map_ofFn, Function.comp_def] at values
  have pt := selectedDeviceResult_pointSound D V p256_order_annihilates messageHash base.pedersen
    tomGT tomHT (fun _ => true) C P o siblings pairs
  rw [returned] at pt
  obtain ⟨_, applyPoint⟩ := pt
  have sound := applyPoint (show IsDeviceEncoding base.transfer.bx (ops.map fun x => x.1.val) from
    values.symm ▸ encoded)
  obtain ⟨Q, hQ, coords, valid, sameK⟩ := sound
  refine ⟨Q, hQ, ?_, valid, sameK⟩
  exact coords.trans (congrArg (fun xs => some (keyXY base.transfer.bx xs)) values)

end DeviceBinding.AcceptedTranscript.G9

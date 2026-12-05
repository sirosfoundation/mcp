-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredAccountSetup

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding
open CanonicalFourSlot Socket MultiEnrollmentPreNonce

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private abbrev AccountSetup := BLSScalar × Nat
variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {Id : AccountSetup → Type}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (registry : ∀ d, PresentationEnrollmentRegistry (Id d) L cfg.bx limbs)
variable (issuers : AccountSetup → Issuer BLSScalar G1 L)
variable (pre : ∀ d, Pre (Id := Id d) (G1 := G1) (L := L) (State := State) (issuers d).PK)

/-- The selected signer, provisioned issuer and actual enrollment caller all
use the account value read from the same public table as the full reader. -/
noncomputable def registeredAccountSource (word payload : ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (wallet : AccountSetup → State → Nonce → P256Point → OracleComp Client Out) : OracleComp Raw Bool :=
  provisionRegisteredAccount word payload fun d =>
    multiEnrolledReadVerifier (cfg := cfg) (registry d) (issuers d) (read d) secret sh (pre d) (wallet d) []

variable (pg : PedGens G1)
local notation "Obs" O => InnerDigestNative.Observation O limbs cfg.reps

/-- The six alternatives use the original account value in every replay. -/
noncomputable def registeredAccountGames (word payload : ByteArray)
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (wallet : AccountSetup → State → Nonce → P256Point → OracleComp Client Out)
    (T U V : Nat) (sg : SigGens G1 L) (outside : ByteArray → BindingDigest) : EnrollmentGames :=
  let d := run (registeredAccountRead word payload) outside
  routedEnrollmentGames (profile := profile) pg (v d) (parsed d) encodeNonce GT HT valid schemaWidth outside secret sh
    (Fin.elim0 : Fin 0 → Fin L) [] (multiEnrollmentCaller (registry d) (issuers d) (pre d)) (wallet d) [] T U V sg

/-- The public account score has the same acceptance distribution as the
registered replay model after the shared SHA setup. -/
theorem registeredAccount_acceptance (word payload : ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (wallet : AccountSetup → State → Nonce → P256Point → OracleComp Client Out)
    (T U V : Nat) (sg : SigGens G1 L) (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps)) :
    let program := fun d => multiEnrolledRawScore (profile := profile) (registry d) pg (v d) (parsed d)
      encodeNonce GT HT valid schemaWidth secret sh (pre d) (wallet d) []
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (↥keys → BindingDigest)) >>= fun x =>
        (registeredAccountGames (profile := profile) registry issuers pre pg word payload v parsed encodeNonce
          GT HT valid schemaWidth secret sh wallet T U V sg
          (ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes x))).accept)
      =ᵈ Prod.fst <$> runPublic (provisionRegisteredAccount word payload program) (ProvisionedEnrollmentSeed.cache seed) := by
  intro program
  obtain ⟨ft, law⟩ := provisionRegisteredAccount_public_execution fits word payload program seed
  refine ⟨ft, fun keys incl => ?_⟩
  let E := ↥keys → BindingDigest
  let W := World limbs cfg.reps
  let perm : (E × SeedTable × W) ≃ BbsWorldDraw limbs cfg.reps keys :=
    ⟨fun z => ((z.2.2,z.2.1),z.1), fun z => (z.2,z.1.2,z.1.1), fun _ => rfl, fun _ => rfl⟩
  let runOne := fun (z : BbsWorldDraw limbs cfg.reps keys) =>
    let outside := ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes z.2)
    simulateQ (Signing.Table.fixed (sha (bbsOutside outside z.1.2) z.1.1))
      (program (run (registeredAccountRead word payload) outside))
  have shuffle := (SampleableType.map_uniformSample_evalDistEq_of_bijective perm.bijective).bind_left runOne
  refine EvalDistEq.trans ?_ (shuffle.trans (law keys incl))
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind E (SeedTable × W), bind_assoc]
  apply _root_.EvalDistEq.bind_right
  intro x
  let outside := ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes x)
  let d := run (registeredAccountRead word payload) outside
  have slice := multiEnrollment_acceptance_fixed_exterior (profile := profile) (registry d) pg (v d) (parsed d)
    encodeNonce GT HT valid schemaWidth secret sh (pre d) (wallet d) [] T U V sg outside
  simp only [SampleableType.uniformSample_prod_eq_bind SeedTable W, perm, program, Equiv.coe_fn_mk, bind_assoc, pure_bind]
  simp only [bind_assoc, pure_bind] at slice
  convert slice using 1
  rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

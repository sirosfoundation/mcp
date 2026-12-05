-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentProvisionedPublicAuthentication
import DeviceBinding.MultiEnrollmentStrong

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket MultiEnrollmentPreNonce

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)

/-- The provisioned reduction resolves the actual issuer domain on its
    signing hash table. The registry and issuance caller receive the target
    public point. The target secret belongs to the signing challenger. -/
noncomputable def provisionedMultiEnrollmentStrongAdversary
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
    (pre : ∀ a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (table : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128) (x : Sample) (Q : P256Point) :
    OracleComp (Signing.SigningSpec P256Scalar ByteArray) (ByteArray × Signing.Signature P256Scalar) :=
  let a := bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag))
  multiEnrollmentStrongAdversary (profile := profile) pg (v a) (parsed a) encodeNonce GT HT valid schemaWidth
    (canonicalRegisteredTargetRegistry width accountIndex deviceIndex separate expected other) (pre a)
    (fun st n pub => padWallet pad (wallet st n pub)) fallback table outsideShake x Q

/-- The two physical passes use at most twice the wallet signing budget.
    Public domain selection, actual issuer queries and padding add no target
    signing queries. -/
theorem provisionedMultiEnrollmentStrongAdversary_budget
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
    (pre : ∀ a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (table : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128) (x : Sample) (Q : P256Point)
    (s : Nat) (budget : ∀ st n, IsQueryBoundP (wallet st n Q) (fun q => physicalSignCost q = true) s) :
    IsQueryBoundP (provisionedMultiEnrollmentStrongAdversary (profile := profile) pg payload pad issuers v parsed
      encodeNonce GT HT valid schemaWidth width accountIndex deviceIndex separate expected other pre wallet fallback table outsideShake x Q)
      (fun q => q.isRight = true) (2 * s) := by
  unfold provisionedMultiEnrollmentStrongAdversary
  exact multiEnrollmentStrongAdversary_budget (profile := profile) pg _ _ encodeNonce GT HT valid schemaWidth
    (canonicalRegisteredTargetRegistry width accountIndex deviceIndex separate expected other) _ _ fallback table outsideShake x Q s
    (fun st n => padWallet_sign pad _ (budget st n))

/-- Sample the SHAKE exterior and one shared SHA environment, then invoke
    the strong challenger with its actual uniform nonzero target key. -/
noncomputable def publicProvisionedRegisteredTargetStrongGame
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
    (pre : ∀ a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps)) (shakeKeys keys : Finset ByteArray) : ProbComp Bool := do
  let e ← $ᵗ (↥shakeKeys → Prefix128)
  let ext ← $ᵗ (↥keys → BindingDigest)
  let outside := ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes ext)
  let (bbsSeed, x, w) ← sampleStrongWorld limbs cfg.reps
  let table := sha (bbsOutside outside bbsSeed) w
  Signing.strongForgeExperiment p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table)
    (provisionedMultiEnrollmentStrongAdversary (profile := profile) pg payload pad issuers v parsed encodeNonce
      GT HT valid schemaWidth width accountIndex deviceIndex separate expected other pre wallet fallback table
      (exteriorShakeTable shakeKeys e) x)

/-- The strong component of the provisioned numerical bound is the ordinary
    strong challenger under the same retained SHA seed and scope's SHAKE law. -/
theorem publicProvisionedRegisteredTargetStrongGame_eq [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536) (issuers : Nat → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
    (pre : ∀ a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps))
    (shakeKeys keys : Finset ByteArray) :
    (publicProvisionedRegisteredTargetTrials (profile := profile) pg payload pad issuers v parsed encodeNonce GT HT valid
      schemaWidth width accountIndex deviceIndex separate expected other pre wallet fallback T U V sg seed shakeKeys keys).strong =ᵈ
      publicProvisionedRegisteredTargetStrongGame (profile := profile) pg payload pad issuers v parsed encodeNonce GT HT valid
        schemaWidth width accountIndex deviceIndex separate expected other pre wallet fallback seed shakeKeys keys := by
  let registry := canonicalRegisteredTargetRegistry width accountIndex deviceIndex separate expected other
  let padded := fun st n pub => padWallet pad (wallet st n pub)
  let outside := fun ext : ↥keys → BindingDigest => ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes ext)
  let domain := fun ext => bbsScalarView (toFieldWord (fixedExpand (outside ext) payload issuerDomainTag))
  simp only [publicProvisionedRegisteredTargetTrials, EnrollmentTrials.average, provisionedMultiEnrollmentTrials,
    publicProvisionedRegisteredTargetStrongGame]
  apply _root_.EvalDistEq.bind_right
  intro e
  let shake := exteriorShakeTable shakeKeys e
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply _root_.EvalDistEq.bind_right
  intro ext
  let a := domain ext
  have game := multiEnrollmentStrongGameAtExterior_eq (profile := profile) pg (v a) (parsed a) encodeNonce GT HT valid
    schemaWidth (outside ext) shake registry (pre a) padded fallback T U V
  refine game.trans ?_
  unfold multiEnrollmentStrongGameAtExterior
  apply _root_.EvalDistEq.bind_right
  intro world
  rcases world with ⟨bbsSeed, x, w⟩
  let table := sha (bbsOutside (outside ext) bbsSeed) w
  have domainMatch : bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) = a := by
    change bbsScalarView (toFieldWord (fixedExpand (sha (bbsOutside (outside ext) bbsSeed) w) payload issuerDomainTag)) = a
    rw [issuerDomain_replay fits]
  change Signing.strongForgeExperiment p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table)
      (multiEnrollmentStrongAdversary (profile := profile) pg (v a) (parsed a) encodeNonce GT HT valid schemaWidth
        registry (pre a) padded fallback table shake x) =ᵈ
    Signing.strongForgeExperiment p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table)
      (provisionedMultiEnrollmentStrongAdversary (profile := profile) pg payload pad issuers v parsed encodeNonce
        GT HT valid schemaWidth width accountIndex deviceIndex separate expected other pre wallet fallback table shake x)
  unfold provisionedMultiEnrollmentStrongAdversary
  rw [domainMatch]

/-- The component of the first-public-schema-query bound is the same strong
    challenger after conditioning on that first SHA reply. Its value is
    retained in the exterior used for both issuance and ECDSA verification. -/
theorem publicSchemaProvisionedRegisteredTargetStrongGame_eq [DecidableEq G1] [DecidableEq Tom]
    (address : ByteArray) (outsideBbs : readFirst bbsTag address = none)
    (outsideDevice : readRole limbs cfg.reps address = none)
    (payload : BindingDigest → ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : BindingDigest → Nat → Issuer BLSScalar G1 L)
    (v : ∀ d a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d a) pg)
    (parsed : ∀ d a n, ParsedBindingTail pg (v d a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
    (pre : ∀ d a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers d a).PK)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) (shakeKeys keys : Finset ByteArray) :
    let seed := fun d : BindingDigest => (⟨address, d, outsideBbs, outsideDevice⟩ : ProvisionedEnrollmentSeed limbs cfg.reps)
    (EnrollmentTrials.average ($ᵗ BindingDigest) (fun d =>
      publicProvisionedRegisteredTargetTrials (profile := profile) pg (payload d) pad (issuers d) (v d) (parsed d) encodeNonce
        GT HT valid schemaWidth width accountIndex deviceIndex separate expected other (pre d) (wallet d) fallback T U V sg
        (some (seed d)) shakeKeys keys)).strong =ᵈ
      ($ᵗ BindingDigest >>= fun d =>
        publicProvisionedRegisteredTargetStrongGame (profile := profile) pg (payload d) pad (issuers d) (v d) (parsed d)
          encodeNonce GT HT valid schemaWidth width accountIndex deviceIndex separate expected other (pre d) (wallet d) fallback
          (some (seed d)) shakeKeys keys) := by
  intro seed
  exact _root_.EvalDistEq.bind_right _ fun d =>
    publicProvisionedRegisteredTargetStrongGame_eq (profile := profile) pg (payload d) pad fits (issuers d) (v d) (parsed d) encodeNonce
      GT HT valid schemaWidth width accountIndex deviceIndex separate expected other (pre d) (wallet d) fallback T U V sg
      (some (seed d)) shakeKeys keys

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

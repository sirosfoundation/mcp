-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredOctetsPublicAuthentication
import DeviceBinding.MultiEnrollmentStrong

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket MultiEnrollmentPreNonce

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)

/-- The reduction resolves the registered OCTETS label and issuer domain on
    its signing hash table. Typed issuance and the wallet receive the target
    public point. The target secret belongs to the signing challenger. -/
noncomputable def registeredOctetsStrongAdversary
    (word payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : (BLSScalar × Nat) → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (pre : ∀ a Q, Pre (Id := Option (OtherRegisteredAccount Q a.1)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : (BLSScalar × Nat) → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (table : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128) (x : Sample) (Q : P256Point) :
    OracleComp (Signing.SigningSpec P256Scalar ByteArray) (ByteArray × Signing.Signature P256Scalar) :=
  let a := run (registeredAccountRead word payload) table
  multiEnrollmentStrongAdversary (profile := profile) pg (v a) (parsed a) encodeNonce GT HT valid schemaWidth
    (fun pub nz => canonicalRegisteredOctetsAccountRegistry width accountIndex deviceIndex separate pub nz a) (pre a)
    (fun st n pub => padWallet pad (wallet a st n pub)) fallback table outsideShake x Q

/-- The two physical passes use at most twice the wallet signing budget.
    Public account/domain setup, actual issuer queries and padding add no target
    signing queries. -/
theorem registeredOctetsStrongAdversary_budget
    (word payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : (BLSScalar × Nat) → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (pre : ∀ a Q, Pre (Id := Option (OtherRegisteredAccount Q a.1)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : (BLSScalar × Nat) → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (table : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128) (x : Sample) (Q : P256Point)
    (s : Nat) (budget : ∀ a st n, IsQueryBoundP (wallet a st n Q) (fun q => physicalSignCost q = true) s) :
    IsQueryBoundP (registeredOctetsStrongAdversary (profile := profile) pg word payload pad issuers v parsed
      encodeNonce GT HT valid schemaWidth width accountIndex deviceIndex separate pre wallet fallback table outsideShake x Q)
      (fun q => q.isRight = true) (2 * s) := by
  let a := run (registeredAccountRead word payload) table
  change IsQueryBoundP (multiEnrollmentStrongAdversary (profile := profile) pg (v a) (parsed a) encodeNonce GT HT valid
    schemaWidth (fun pub nz => canonicalRegisteredOctetsAccountRegistry width accountIndex deviceIndex separate pub nz a)
    (pre a) (fun st n pub => padWallet pad (wallet a st n pub)) fallback table outsideShake x Q) _ _
  exact multiEnrollmentStrongAdversary_budget (profile := profile) pg _ _ encodeNonce GT HT valid schemaWidth
    (fun pub nz => canonicalRegisteredOctetsAccountRegistry width accountIndex deviceIndex separate pub nz a)
    _ _ fallback table outsideShake x Q s (fun st n => padWallet_sign pad _ (budget a st n))

/-- Sample the SHAKE exterior and one shared SHA environment, then invoke
    the strong challenger with its actual uniform nonzero target key. -/
noncomputable def publicRegisteredOctetsTargetStrongGame
    (word payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : (BLSScalar × Nat) → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (pre : ∀ a Q, Pre (Id := Option (OtherRegisteredAccount Q a.1)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : (BLSScalar × Nat) → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (seed : ProvisionedEnrollmentSeed limbs cfg.reps) (shakeKeys keys : Finset ByteArray) : ProbComp Bool := do
  let e ← $ᵗ (↥shakeKeys → Prefix128)
  let ext ← $ᵗ (↥keys → BindingDigest)
  let outside := ProvisionedEnrollmentSeed.exterior (some seed) (bbsOutsideBytes ext)
  let (bbsSeed, x, w) ← sampleStrongWorld limbs cfg.reps
  let table := sha (bbsOutside outside bbsSeed) w
  Signing.strongForgeExperiment p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table)
    (registeredOctetsStrongAdversary (profile := profile) pg word payload pad issuers v parsed encodeNonce
      GT HT valid schemaWidth width accountIndex deviceIndex separate pre wallet fallback table
      (exteriorShakeTable shakeKeys e) x)

/-- The OCTETS account bound uses the ordinary strong challenger under the
    same retained SHA seed and exterior SHAKE law. -/
theorem publicRegisteredOctetsTargetStrongGame_eq [DecidableEq G1] [DecidableEq Tom]
    (word payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536) (issuers : (BLSScalar × Nat) → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (pre : ∀ a Q, Pre (Id := Option (OtherRegisteredAccount Q a.1)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : (BLSScalar × Nat) → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) (seed : ProvisionedEnrollmentSeed limbs cfg.reps)
    (shakeKeys keys : Finset ByteArray) :
    (publicRegisteredOctetsTargetTrials (profile := profile) pg word payload pad issuers v parsed encodeNonce GT HT valid
      schemaWidth width accountIndex deviceIndex separate pre wallet fallback T U V sg seed shakeKeys keys).strong =ᵈ
      publicRegisteredOctetsTargetStrongGame (profile := profile) pg word payload pad issuers v parsed encodeNonce GT HT valid
        schemaWidth width accountIndex deviceIndex separate pre wallet fallback seed shakeKeys keys := by
  let registry := canonicalRegisteredOctetsAccountRegistry width accountIndex deviceIndex separate
  let padded := fun a st n pub => padWallet pad (wallet a st n pub)
  let outside := fun ext : ↥keys → BindingDigest => ProvisionedEnrollmentSeed.exterior (some seed) (bbsOutsideBytes ext)
  let registered := fun ext => run (registeredAccountRead word payload) (outside ext)
  simp only [publicRegisteredOctetsTargetTrials, EnrollmentTrials.average, registeredAccountTrials,
    publicRegisteredOctetsTargetStrongGame]
  apply _root_.EvalDistEq.bind_right
  intro e
  let shake := exteriorShakeTable shakeKeys e
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply _root_.EvalDistEq.bind_right
  intro ext
  let a := registered ext
  have game := multiEnrollmentStrongGameAtExterior_eq (profile := profile) pg (v a) (parsed a) encodeNonce GT HT valid
    schemaWidth (outside ext) shake (fun pub nz => registry pub nz a) (pre a) (padded a) fallback T U V
  refine game.trans ?_
  unfold multiEnrollmentStrongGameAtExterior
  apply _root_.EvalDistEq.bind_right
  intro world
  rcases world with ⟨bbsSeed, x, w⟩
  let table := sha (bbsOutside (outside ext) bbsSeed) w
  have setupMatch : run (registeredAccountRead word payload) table = a := by
    change run (registeredAccountRead word payload) (sha (bbsOutside (outside ext) bbsSeed) w) = a
    rw [registeredAccountRead_replay fits]
  change Signing.strongForgeExperiment p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table)
      (multiEnrollmentStrongAdversary (profile := profile) pg (v a) (parsed a) encodeNonce GT HT valid schemaWidth
        (fun pub nz => registry pub nz a) (pre a) (padded a) fallback table shake x) =ᵈ
    Signing.strongForgeExperiment p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table)
      (registeredOctetsStrongAdversary (profile := profile) pg word payload pad issuers v parsed encodeNonce
        GT HT valid schemaWidth width accountIndex deviceIndex separate pre wallet fallback table shake x)
  unfold registeredOctetsStrongAdversary
  rw [setupMatch]

/-- The component of the first-public-schema-query bound is the same strong
    challenger after conditioning on that first SHA reply. Its value is
    retained in the exterior used for both issuance and ECDSA verification. -/
theorem publicSchemaRegisteredOctetsTargetStrongGame_eq [DecidableEq G1] [DecidableEq Tom]
    (address : ByteArray) (outsideBbs : readFirst bbsTag address = none)
    (outsideDevice : readRole limbs cfg.reps address = none)
    (word payload : BindingDigest → ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : BindingDigest → (BLSScalar × Nat) → Issuer BLSScalar G1 L)
    (v : ∀ d a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d a) pg)
    (parsed : ∀ d a n, ParsedBindingTail pg (v d a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (pre : ∀ d a Q, Pre (Id := Option (OtherRegisteredAccount Q a.1)) (G1 := G1) (L := L) (State := State) (issuers d a).PK)
    (wallet : BindingDigest → (BLSScalar × Nat) → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) (shakeKeys keys : Finset ByteArray) :
    let seed := fun d : BindingDigest => (⟨address, d, outsideBbs, outsideDevice⟩ : ProvisionedEnrollmentSeed limbs cfg.reps)
    (EnrollmentTrials.average ($ᵗ BindingDigest) (fun d =>
      publicRegisteredOctetsTargetTrials (profile := profile) pg (word d) (payload d) pad (issuers d) (v d) (parsed d) encodeNonce
        GT HT valid schemaWidth width accountIndex deviceIndex separate (pre d) (wallet d) fallback T U V sg
        (seed d) shakeKeys keys)).strong =ᵈ
      ($ᵗ BindingDigest >>= fun d =>
        publicRegisteredOctetsTargetStrongGame (profile := profile) pg (word d) (payload d) pad (issuers d) (v d) (parsed d)
          encodeNonce GT HT valid schemaWidth width accountIndex deviceIndex separate (pre d) (wallet d) fallback
          (seed d) shakeKeys keys) := by
  intro seed
  exact _root_.EvalDistEq.bind_right _ fun d =>
    publicRegisteredOctetsTargetStrongGame_eq (profile := profile) pg (word d) (payload d) pad fits (issuers d) (v d) (parsed d) encodeNonce
      GT HT valid schemaWidth width accountIndex deviceIndex separate (pre d) (wallet d) fallback T U V sg
      (seed d) shakeKeys keys

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

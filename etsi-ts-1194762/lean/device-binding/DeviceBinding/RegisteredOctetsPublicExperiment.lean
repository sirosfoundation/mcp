-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentProvisionedPublicExperiment
import DeviceBinding.RegisteredAccountGames

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd CanonicalFourSlot Socket ENNReal MultiEnrollmentPreNonce

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- The selected entry uses the actual registered OCTETS scalar. Other
    nonidentity device keys can obtain credentials with a distinct value. -/
noncomputable def canonicalRegisteredOctetsAccountRegistry {width L limbs : Nat}
    (widthValid : width = 64 ∨ width = 96 ∨ width = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (Q : P256Point) (nonzero : Q ≠ 0) (account : BLSScalar × Nat) :
    PresentationEnrollmentRegistry (Option (OtherRegisteredAccount Q account.1)) L width limbs :=
  registeredAccountRegistry Q (canonicalDeviceEnrollment width widthValid Q nonzero)
    widthValid account.1 accountIndex deviceIndex separate

private structure RegisteredOctetsReadState {G1 State Nonce : Type} {L : Nat}
    (issuers : (BLSScalar × Nat) → Issuer BLSScalar G1 L) where
  account : BLSScalar × Nat
  issuerKey : (issuers account).PK
  state : State
  nonce : Nonce

variable {G1 Out State Nonce : Type} {limbs L : Nat} {cfg : TransferConfig}
variable {Id : P256Point → (BLSScalar × Nat) → Type} [SampleableType Nonce]
variable (registry : ∀ Q, Q ≠ 0 → ∀ c, PresentationEnrollmentRegistry (Id Q c) L cfg.bx limbs)
variable (word payload : ByteArray) (issuers : (BLSScalar × Nat) → Issuer BLSScalar G1 L)
variable (reader : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
variable (pre : ∀ a Q, MultiEnrollmentPreNonce.Pre (Id := Id Q a) (G1 := G1) (L := L) (State := State) (issuers a).PK)
variable (wallet : (BLSScalar × Nat) → State → Nonce → P256Point → OracleComp Client Out)

private noncomputable def targetAccountSetup (d : EnrollmentSecret) :
    OracleComp Raw (RegisteredOctetsReadState (State := State) (Nonce := Nonce) issuers) :=
  provisionRegisteredAccount word payload fun a => do
    let Q := d.val • p256Generator
    let reg := registry Q (smul_ne_zero d.property p256Generator_ne_zero) a
    let k ← liftComp (issuers a).keyGen Raw
    let z ← liftComp (MultiEnrollmentPreNonce.preNonceDraw reg (issuers a) k (pre a Q)) Raw
    pure ⟨a, (issuers a).pk k, z.1.1, z.2⟩

private noncomputable def registeredOctetsSetup :
    OracleComp Raw (EnrollmentSecret × RegisteredOctetsReadState (State := State) (Nonce := Nonce) issuers) := do
  let d ← liftComp (Signing.sampleSigningKey P256Scalar) Raw
  let z ← targetAccountSetup (cfg := cfg) registry word payload issuers pre d
  pure (d, z)

/-- The target signing key is freshly sampled before the six chronological
    SHA reads that register the OCTETS label and issuer domain. The original
    prover and verifier run on the retained SHA and lazy SHAKE tables. -/
noncomputable def mixedRegisteredOctetsTargetAuthentication : OracleComp MixedPublicReads Bool :=
  preparedMixedRead (registeredOctetsSetup (cfg := cfg) registry word payload issuers pre)
    (fun z => z.1.val) (fun z => wallet z.2.account z.2.state z.2.nonce (z.1.val • p256Generator))
    (fun z => reader z.2.account z.2.issuerKey z.2.nonce)

/-- Fixing the SHAKE exterior and independently drawn target key leaves the
    actual account and issuer registration queries in the same SHA execution. -/
theorem mixedRegisteredOctetsTargetAuthentication_law (cache : Cache) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let draw := $ᵗ (↥keys → Prefix128)
      let fixed := fun e (d : EnrollmentSecret) =>
        let Q := d.val • p256Generator
        let reg := registry Q (smul_ne_zero d.property p256Generator_ne_zero)
        registeredAccountSource (cfg := cfg) reg issuers (fun a => pre a Q) word payload reader d.val
          (exteriorShakeTable keys e) wallet
      (draw >>= fun e => Signing.sampleSigningKey P256Scalar >>= fun d =>
        Prod.fst <$> runPublic (fixed e d) cache) =ᵈ
        runMixedPublic (mixedRegisteredOctetsTargetAuthentication (cfg := cfg) registry word payload issuers reader pre wallet) cache := by
  obtain ⟨ft, law⟩ := preparedRead_lazyPublic_law (registeredOctetsSetup (cfg := cfg) registry word payload issuers pre)
    (fun z => z.1.val) (fun z => wallet z.2.account z.2.state z.2.nonce (z.1.val • p256Generator))
    (fun z => reader z.2.account z.2.issuerKey z.2.nonce) cache
  refine ⟨ft, fun keys incl => ?_⟩
  intro draw fixed
  refine EvalDistEq.trans ?_ (law keys incl)
  apply _root_.EvalDistEq.bind_right
  intro e
  have setupBind {A B : Type} (P : OracleComp Raw A) (next : A → OracleComp Raw B) :
      runPublic (P >>= next) cache = runPublic P cache >>= fun z => runPublic (next z.1) z.2 := by
    simp only [runPublic, simulateQ_bind, StateT.run_bind]
  simp only [registeredOctetsSetup, bind_assoc, pure_bind]
  rw [setupBind, runPublic_lift_draw, bind_map_left, map_bind]
  simp only [fixed, targetAccountSetup, registeredAccountSource, provisionRegisteredAccount,
    multiEnrolledReadVerifier, withMultiEnrollment, bind_assoc, pure_bind]
  rfl

/-- Average the fixed-key bounds after actual issuer provisioning and across
    the public SHAKE table. The SHA seed stays in the same cache throughout. -/
theorem mixedRegisteredOctetsTargetAuthentication_average
    (trials : (ByteArray → Prefix128) → EnrollmentSecret → Finset ByteArray → EnrollmentTrials)
    (Q N cost : ℝ) (err : ℝ≥0∞) (Qone : 1 ≤ Q) (Nnonneg : 0 ≤ N) (costNonneg : 0 ≤ cost)
    (cache : Cache)
    (bound : ∀ sh (d : EnrollmentSecret), ∃ ft : Finset ByteArray, ∀ keys, ft ⊆ keys →
      let pub := d.val • p256Generator
      let reg := registry pub (smul_ne_zero d.property p256Generator_ne_zero)
      let actual := registeredAccountSource (cfg := cfg) reg issuers (fun a => pre a pub) word payload reader d.val sh wallet
      let p := (adv (Prod.fst <$> runPublic actual cache)).toReal
      let g := trials sh d keys
      p^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N)) :
    let p := (adv (runMixedPublic
      (mixedRegisteredOctetsTargetAuthentication (cfg := cfg) registry word payload issuers reader pre wallet) cache)).toReal
    ∃ sf : Finset ByteArray, ∀ sk : Finset ByteArray, sf ⊆ sk →
    ∃ hf : Finset ByteArray, ∀ hk : Finset ByteArray, hf ⊆ hk →
      let g := EnrollmentTrials.average ($ᵗ (↥sk → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar)
          (fun d => trials (exteriorShakeTable sk e) d hk))
      p^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N) := by
  let actual := runMixedPublic
    (mixedRegisteredOctetsTargetAuthentication (cfg := cfg) registry word payload issuers reader pre wallet) cache
  let fixed := fun sh (d : EnrollmentSecret) =>
    let pub := d.val • p256Generator
    let reg := registry pub (smul_ne_zero d.property p256Generator_ne_zero)
    Prod.fst <$> runPublic (registeredAccountSource (cfg := cfg) reg issuers (fun a => pre a pub) word payload
      reader d.val sh wallet) cache
  exact averageTargetWithExteriorShake actual fixed trials Q N cost err Qone Nnonneg costNonneg
    (mixedRegisteredOctetsTargetAuthentication_law (cfg := cfg) registry word payload issuers reader pre wallet cache) bound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentPublicExperiment
import DeviceBinding.ProvisionedMultiEnrollmentGames

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private structure ProvisionedMultiReadState {G1 State Nonce : Type} {L : Nat}
    (issuers : Nat → Issuer BLSScalar G1 L) where
  domain : Nat
  issuerKey : (issuers domain).PK
  state : State
  nonce : Nonce

variable {G1 Out State Nonce : Type} {limbs L : Nat} {cfg : TransferConfig}
variable {Id : P256Point → Type} [SampleableType Nonce]
variable (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
variable (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
variable (reader : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
variable (pre : ∀ a Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) (issuers a).PK)
variable (wallet : State → Nonce → P256Point → OracleComp Client Out)

private noncomputable def targetIssuerSetup (d : EnrollmentSecret) :
    OracleComp Raw (ProvisionedMultiReadState (State := State) (Nonce := Nonce) issuers) :=
  provisionIssuer payload fun a => do
    let Q := d.val • p256Generator
    let reg := registry Q (smul_ne_zero d.property p256Generator_ne_zero)
    let k ← liftComp (issuers a).keyGen Raw
    let z ← liftComp (MultiEnrollmentPreNonce.preNonceDraw reg (issuers a) k (pre a Q)) Raw
    pure ⟨a, (issuers a).pk k, z.1.1, z.2⟩

private noncomputable def provisionedSetup :
    OracleComp Raw (EnrollmentSecret × ProvisionedMultiReadState (State := State) (Nonce := Nonce) issuers) := do
  let d ← liftComp (Signing.sampleSigningKey P256Scalar) Raw
  let z ← targetIssuerSetup (cfg := cfg) registry payload issuers pre d
  pure (d, z)

/-- The selected signing key is freshly sampled before the actual public SHA
    domain expansion and typed issuance. The original source verifier and its
    wallet run on the retained SHA table and the ordinary lazy SHAKE oracle. -/
noncomputable def mixedProvisionedTargetAuthentication : OracleComp MixedPublicReads Bool :=
  preparedMixedRead (provisionedSetup (cfg := cfg) registry payload issuers pre)
    (fun z => z.1.val) (fun z => wallet z.2.state z.2.nonce (z.1.val • p256Generator))
    (fun z => reader z.2.domain z.2.issuerKey z.2.nonce)

/-- Fixing the exterior SHAKE function and the independently drawn target key
    leaves the same public SHA provisioning and original source verification. -/
theorem mixedProvisionedTargetAuthentication_law (cache : Cache) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let draw := $ᵗ (↥keys → Prefix128)
      let fixed := fun e (d : EnrollmentSecret) =>
        let Q := d.val • p256Generator
        let reg := registry Q (smul_ne_zero d.property p256Generator_ne_zero)
        provisionedMultiEnrolledReadVerifier (cfg := cfg) reg payload issuers reader d.val
          (exteriorShakeTable keys e) (fun a => pre a Q) wallet []
      (draw >>= fun e => Signing.sampleSigningKey P256Scalar >>= fun d =>
        Prod.fst <$> runPublic (fixed e d) cache) =ᵈ
        runMixedPublic (mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers reader pre wallet) cache := by
  obtain ⟨ft, law⟩ := preparedRead_lazyPublic_law (provisionedSetup (cfg := cfg) registry payload issuers pre)
    (fun z => z.1.val) (fun z => wallet z.2.state z.2.nonce (z.1.val • p256Generator))
    (fun z => reader z.2.domain z.2.issuerKey z.2.nonce) cache
  refine ⟨ft, fun keys incl => ?_⟩
  intro draw fixed
  refine EvalDistEq.trans ?_ (law keys incl)
  apply _root_.EvalDistEq.bind_right
  intro e
  have setupBind {A B : Type} (P : OracleComp Raw A) (next : A → OracleComp Raw B) :
      runPublic (P >>= next) cache = runPublic P cache >>= fun z => runPublic (next z.1) z.2 := by
    simp only [runPublic, simulateQ_bind, StateT.run_bind]
  simp only [provisionedSetup, bind_assoc, pure_bind]
  rw [setupBind, runPublic_lift_draw, bind_map_left, map_bind]
  simp only [fixed, targetIssuerSetup, provisionedMultiEnrolledReadVerifier, provisionIssuer,
    multiEnrolledReadVerifier, withMultiEnrollment, bind_assoc, pure_bind]
  rfl

/-- Average a target-key bound under the actual lazy SHAKE law. Finite SHA
    covers can depend on both the sampled target and the exterior SHAKE table. -/
theorem averageTargetWithExteriorShake
    (actual : ProbComp Bool) (fixed : (ByteArray → Prefix128) → EnrollmentSecret → ProbComp Bool)
    (trials : (ByteArray → Prefix128) → EnrollmentSecret → Finset ByteArray → EnrollmentTrials)
    (Q N cost : ℝ) (err : ℝ≥0∞) (Qone : 1 ≤ Q) (Nnonneg : 0 ≤ N) (costNonneg : 0 ≤ cost)
    (law : ∃ sf : Finset ByteArray, ∀ sk : Finset ByteArray, sf ⊆ sk →
      (($ᵗ (↥sk → Prefix128)) >>= fun e => Signing.sampleSigningKey P256Scalar >>= fun d =>
        fixed (exteriorShakeTable sk e) d) =ᵈ actual)
    (bound : ∀ sh (d : EnrollmentSecret), ∃ ft : Finset ByteArray, ∀ keys, ft ⊆ keys →
      let p := (adv (fixed sh d)).toReal
      let g := trials sh d keys
      p^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N)) :
    let p := (adv actual).toReal
    ∃ sf : Finset ByteArray, ∀ sk : Finset ByteArray, sf ⊆ sk →
    ∃ hf : Finset ByteArray, ∀ hk : Finset ByteArray, hf ⊆ hk →
      let g := EnrollmentTrials.average ($ᵗ (↥sk → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar)
          (fun d => trials (exteriorShakeTable sk e) d hk))
      p^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N) := by
  intro p
  obtain ⟨sf, law⟩ := law
  refine ⟨sf, fun sk inc => ?_⟩
  let shake := exteriorShakeTable sk
  let run := fun (e : ↥sk → Prefix128) (d : EnrollmentSecret) => fixed (shake e) d
  let one := fun e (d : EnrollmentSecret) keys =>
    let g := trials (shake e) d keys
    let t := (adv (run e d)).toReal
    t^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + t / N)
  have byTable (e : ↥sk → Prefix128) := commonEnrollmentFootprint (one e) (bound (shake e))
  obtain ⟨hf, covers⟩ := commonEnrollmentFootprint (fun e keys => ∀ d, one e d keys) byTable
  refine ⟨hf, fun hk inside => ?_⟩
  intro games
  let keyDraw := Signing.sampleSigningKey P256Scalar
  have byKey (e : ↥sk → Prefix128) := averageEnrollmentQuadratic keyDraw (run e)
    (fun d => trials (shake e) d hk) Q N cost err Qone Nnonneg costNonneg (fun d _ => covers hk inside e d)
  have total := averageEnrollmentQuadratic ($ᵗ (↥sk → Prefix128)) (fun e => keyDraw >>= run e)
    (fun e => EnrollmentTrials.average keyDraw (fun d => trials (shake e) d hk))
    Q N cost err Qone Nnonneg costNonneg (fun e _ => byKey e)
  have rate := (law sk inc).prEvent_eq (· = true)
  change adv (($ᵗ (↥sk → Prefix128)) >>= fun e => keyDraw >>= run e) =
    adv actual at rate
  dsimp only at total
  dsimp only [p, games]
  rw [← rate]
  exact total

/-- Average the fixed-key bounds after actual issuer provisioning and across
    the public SHAKE table. The SHA seed stays in the same cache throughout. -/
theorem mixedProvisionedTargetAuthentication_average
    (trials : (ByteArray → Prefix128) → EnrollmentSecret → Finset ByteArray → EnrollmentTrials)
    (Q N cost : ℝ) (err : ℝ≥0∞) (Qone : 1 ≤ Q) (Nnonneg : 0 ≤ N) (costNonneg : 0 ≤ cost)
    (cache : Cache)
    (bound : ∀ sh (d : EnrollmentSecret), ∃ ft : Finset ByteArray, ∀ keys, ft ⊆ keys →
      let pub := d.val • p256Generator
      let reg := registry pub (smul_ne_zero d.property p256Generator_ne_zero)
      let actual := provisionedMultiEnrolledReadVerifier (cfg := cfg) reg payload issuers reader d.val sh
        (fun a => pre a pub) wallet []
      let p := (adv (Prod.fst <$> runPublic actual cache)).toReal
      let g := trials sh d keys
      p^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N)) :
    let p := (adv (runMixedPublic
      (mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers reader pre wallet) cache)).toReal
    ∃ sf : Finset ByteArray, ∀ sk : Finset ByteArray, sf ⊆ sk →
    ∃ hf : Finset ByteArray, ∀ hk : Finset ByteArray, hf ⊆ hk →
      let g := EnrollmentTrials.average ($ᵗ (↥sk → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar)
          (fun d => trials (exteriorShakeTable sk e) d hk))
      p^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N) := by
  let actual := runMixedPublic
    (mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers reader pre wallet) cache
  let fixed := fun sh (d : EnrollmentSecret) =>
    let pub := d.val • p256Generator
    let reg := registry pub (smul_ne_zero d.property p256Generator_ne_zero)
    Prod.fst <$> runPublic (provisionedMultiEnrolledReadVerifier (cfg := cfg) reg payload issuers reader d.val sh
      (fun a => pre a pub) wallet []) cache
  exact averageTargetWithExteriorShake actual fixed trials Q N cost err Qone Nnonneg costNonneg
    (mixedProvisionedTargetAuthentication_law (cfg := cfg) registry payload issuers reader pre wallet cache) bound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentReadVerifier
import DeviceBinding.MixedPublicShakeExecution

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd CanonicalFourSlot Socket
open Signing.ReplayAuxiliary (embed resolve resolve_embed)

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000

/-- A setup may use the public SHA table, draw a device key, issue credentials and
sample a nonce. The original signer and verifier then use both public tables. -/
noncomputable def preparedMixedRead {Z Out : Type} (setup : OracleComp Raw Z)
    (key : Z → P256Scalar) (client : Z → OracleComp Client Out)
    (reader : Z → Out → OracleComp VerifierReads (Option ByteArray)) : OracleComp MixedPublicReads Bool := do
  let z ← embed setup
  mixedOriginalRead (key z) (client z) [] (reader z)

/-- Fixing the exterior SHAKE replies before setup preserves the distribution
of the original acceptance and signing-log freshness bit, even when setup has
already queried SHA. -/
theorem preparedRead_lazyPublic_law {Z Out : Type} (setup : OracleComp Raw Z)
    (key : Z → P256Scalar) (client : Z → OracleComp Client Out)
    (reader : Z → Out → OracleComp VerifierReads (Option ByteArray)) (cache : Cache) :
    let mixed := preparedMixedRead setup key client reader
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let draw := $ᵗ (↥keys → Prefix128)
      let fixed := fun e => setup >>= fun z =>
        originalReadVerifier (key z) (exteriorShakeTable keys e) (client z) [] (reader z)
      (draw >>= fun e => Prod.fst <$> runPublic (fixed e) cache) =ᵈ runMixedPublic mixed cache := by
  intro mixed
  obtain ⟨ft,law⟩ := mixedPublic_lazyShakeLaw mixed cache
  refine ⟨ft, fun keys incl => ?_⟩
  intro draw fixed
  refine EvalDistEq.trans ?_ (law keys incl)
  apply _root_.EvalDistEq.bind_right
  intro e
  let outside := exteriorShakeTable keys e
  let run := fun (words : DigestWords) z => fixedMixedShake (joinedShake outside words)
    (mixedOriginalRead (key z) (client z) [] (reader z))
  have before : fixed e = (setup >>= fun z => liftComp ($ᵗ Sample) Raw >>= fun s => run s.1 z) := by
    simp only [fixed, outside, originalReadVerifier, run, mixedOriginalRead_fixed]
  have after (words : DigestWords) : fixedMixedShake (joinedShake outside words) mixed = (setup >>= run words) := by
    simp only [mixed, preparedMixedRead, fixedMixedShake, simulateQ_bind, resolve_embed]
    rfl
  have setupLaw (next : Z → OracleComp Raw Bool) :
      Prod.fst <$> runPublic (setup >>= next) cache =
        (runPublic setup cache >>= fun z => Prod.fst <$> runPublic (next z.1) z.2) := by
    simp only [runPublic, simulateQ_bind, StateT.run_bind, map_bind]
  change (Prod.fst <$> runPublic (fixed e) cache) =ᵈ (($ᵗ DigestWords) >>= fun words =>
    Prod.fst <$> runPublic (fixedMixedShake (joinedShake outside words) mixed) cache)
  rw [before, setupLaw]
  simp only [runPublic_independent_prelude, after, setupLaw]
  let trial := fun (z : Z × Cache) (s : Sample) => Prod.fst <$> runPublic (run s.1 z.1) z.2
  refine (OracleComp.EvalDistEq.bind_bind_swap (runPublic setup cache) ($ᵗ Sample) trial).trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind DigestWords Prefix128]
  simp only [bind_assoc, pure_bind, trial]
  apply _root_.EvalDistEq.bind_right
  intro words
  exact OracleComp.EvalDistEq.bind_const ($ᵗ Prefix128) _

/-- The selected P-256 secret stays inside the signer. The enrollment policy,
the pre-nonce caller, and the wallet receive the public point only. Owner
identifiers may depend on that point, allowing all other valid device keys. -/
private structure MultiReadState (PK State Nonce : Type) where
  key : EnrollmentSecret
  issuerKey : PK
  state : State
  nonce : Nonce

section PublicTarget
variable {G1 Out State Nonce : Type} {L limbs : Nat} {cfg : TransferConfig} [SampleableType Nonce]
variable {Id : P256Point → Type}
variable (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
variable (I : Issuer BLSScalar G1 L)
variable (reader : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
variable (pre : ∀ Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) I.PK)
variable (wallet : State → Nonce → P256Point → OracleComp Client Out)

private noncomputable def targetSetup : OracleComp Raw (MultiReadState I.PK State Nonce) := do
  let k ← liftComp (Signing.sampleSigningKey P256Scalar) Raw
  let Q := k.val • p256Generator
  let reg := registry Q (smul_ne_zero k.property p256Generator_ne_zero)
  let issuer ← liftComp I.keyGen Raw
  let z ← liftComp (MultiEnrollmentPreNonce.preNonceDraw reg I issuer (pre Q)) Raw
  pure ⟨k, I.pk issuer, z.1.1, z.2⟩

/-- Multi-enrollment authentication on the ordinary public SHA-256 and SHAKE
ports, with one honestly sampled signing key for the target. -/
noncomputable def mixedTargetAuthentication : OracleComp MixedPublicReads Bool :=
  preparedMixedRead (targetSetup (cfg := cfg) registry I pre)
    (fun z => z.key.val) (fun z => wallet z.state z.nonce (z.key.val • p256Generator))
    (fun z => reader z.issuerKey z.nonce)

/-- The two public tables and the target key are sampled once per original
run. The right-hand conditional experiment exposes no target secret to the
issuer caller or wallet. -/
theorem mixedTargetAuthentication_law (cache : Cache) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let draw := $ᵗ (↥keys → Prefix128)
      let fixed := fun e (k : EnrollmentSecret) =>
        let Q := k.val • p256Generator
        let reg := registry Q (smul_ne_zero k.property p256Generator_ne_zero)
        multiEnrolledReadVerifier (cfg := cfg) reg I reader k.val (exteriorShakeTable keys e) (pre Q) wallet []
      (draw >>= fun e => Signing.sampleSigningKey P256Scalar >>= fun k =>
        Prod.fst <$> runPublic (fixed e k) cache) =ᵈ
        runMixedPublic (mixedTargetAuthentication (cfg := cfg) registry I reader pre wallet) cache := by
  obtain ⟨ft,law⟩ := preparedRead_lazyPublic_law (targetSetup (cfg := cfg) registry I pre)
    (fun z => z.key.val) (fun z => wallet z.state z.nonce (z.key.val • p256Generator))
    (fun z => reader z.issuerKey z.nonce) cache
  refine ⟨ft, fun keys incl => ?_⟩
  intro draw fixed
  refine EvalDistEq.trans ?_ (law keys incl)
  apply _root_.EvalDistEq.bind_right
  intro e
  have setupBind {A B : Type} (P : OracleComp Raw A) (next : A → OracleComp Raw B) :
      runPublic (P >>= next) cache = runPublic P cache >>= fun z => runPublic (next z.1) z.2 := by
    simp only [runPublic, simulateQ_bind, StateT.run_bind]
  simp only [targetSetup, bind_assoc, pure_bind]
  rw [setupBind, runPublic_lift_draw, bind_map_left, map_bind]
  rfl

/-- Combine fixed-key six-game inequalities for this actual experiment. The
same target key and public tables are averaged in the six reductions. -/
theorem mixedTargetAuthentication_average
    (trials : (ByteArray → Prefix128) → EnrollmentSecret → Finset ByteArray → EnrollmentTrials)
    (Q N cost : ℝ) (err : ENNReal) (Qone : 1 ≤ Q) (Nnonneg : 0 ≤ N) (costNonneg : 0 ≤ cost)
    (cache : Cache)
    (bound : ∀ sh (k : EnrollmentSecret), ∃ ft : Finset ByteArray, ∀ keys, ft ⊆ keys →
      let pub := k.val • p256Generator
      let reg := registry pub (smul_ne_zero k.property p256Generator_ne_zero)
      let actual := multiEnrolledReadVerifier (cfg := cfg) reg I reader k.val sh (pre pub) wallet []
      let p := (adv (Prod.fst <$> runPublic actual cache)).toReal
      let g := trials sh k keys
      p^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N)) :
    let p := (adv (runMixedPublic (mixedTargetAuthentication (cfg := cfg) registry I reader pre wallet) cache)).toReal
    ∃ sf : Finset ByteArray, ∀ sk : Finset ByteArray, sf ⊆ sk →
    ∃ hf : Finset ByteArray, ∀ hk : Finset ByteArray, hf ⊆ hk →
      let g := EnrollmentTrials.average ($ᵗ (↥sk → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar)
          (fun k => trials (exteriorShakeTable sk e) k hk))
      p^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N) := by
  intro p
  obtain ⟨sf, law⟩ := mixedTargetAuthentication_law (cfg := cfg) registry I reader pre wallet cache
  refine ⟨sf, fun sk inc => ?_⟩
  let shake := exteriorShakeTable sk
  let fixed := fun (e : ↥sk → Prefix128) (k : EnrollmentSecret) =>
    let pub := k.val • p256Generator
    let reg := registry pub (smul_ne_zero k.property p256Generator_ne_zero)
    Prod.fst <$> runPublic (multiEnrolledReadVerifier (cfg := cfg) reg I reader k.val (shake e) (pre pub) wallet []) cache
  let one := fun e (k : EnrollmentSecret) keys =>
    let g := trials (shake e) k keys
    let t := (adv (fixed e k)).toReal
    t^2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + t / N)
  have byTable (e : ↥sk → Prefix128) := commonEnrollmentFootprint (one e) (bound (shake e))
  obtain ⟨hf, covers⟩ := commonEnrollmentFootprint (fun e keys => ∀ k, one e k keys) byTable
  refine ⟨hf, fun hk inside => ?_⟩
  intro games
  let keyDraw := Signing.sampleSigningKey P256Scalar
  have byKey (e : ↥sk → Prefix128) := averageEnrollmentQuadratic keyDraw (fixed e)
    (fun k => trials (shake e) k hk) Q N cost err Qone Nnonneg costNonneg (fun k _ => covers hk inside e k)
  have total := averageEnrollmentQuadratic ($ᵗ (↥sk → Prefix128)) (fun e => keyDraw >>= fixed e)
    (fun e => EnrollmentTrials.average keyDraw (fun k => trials (shake e) k hk))
    Q N cost err Qone Nnonneg costNonneg (fun e _ => byKey e)
  have rate := (law sk inc).prEvent_eq (· = true)
  change adv (($ᵗ (↥sk → Prefix128)) >>= fun e => keyDraw >>= fixed e) =
    adv (runMixedPublic (mixedTargetAuthentication (cfg := cfg) registry I reader pre wallet) cache) at rate
  dsimp only at total
  dsimp only [p, games]
  rw [← rate]
  exact total

end PublicTarget

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentProvisionedPublicExperiment
import DeviceBinding.ProvisionedMultiEnrollmentAuthenticationNumeric
import DeviceBinding.RegisteredSchemaAverage

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket MultiEnrollmentPreNonce ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- The selected target uses the relying party's registered scalar. The
    issuer assigns each other public key a scalar distinct from the target. -/
noncomputable def canonicalRegisteredTargetRegistry {width L limbs : Nat}
    (widthValid : width = 64 ∨ width = 96 ∨ width = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
    (Q : P256Point) (nonzero : Q ≠ 0) : PresentationEnrollmentRegistry (Option (OtherDeviceKey Q)) L width limbs where
  selectorIndex := accountIndex
  selector
    | none => expected
    | some key => (other key.val).val
  deviceIndex := deviceIndex
  selector_separate := separate
  publicKey
    | none => Q
    | some key => key.val
  enrollment
    | none => canonicalDeviceEnrollment width widthValid Q nonzero
    | some key => canonicalDeviceEnrollment width widthValid key.val key.property.1

theorem canonicalRegisteredTargetRegistry_separates {width L limbs : Nat}
    (widthValid : width = 64 ∨ width = 96 ∨ width = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
    (Q : P256Point) (nonzero : Q ≠ 0) :
    (canonicalRegisteredTargetRegistry widthValid accountIndex deviceIndex separate expected other Q nonzero).Separates none := by
  intro owner h
  cases owner with
  | none => rfl
  | some key => exact ((other key.val).property h).elim

/-- The two-selector special case of the registered target registry. -/
noncomputable abbrev canonicalChosenTargetRegistry {width L limbs : Nat}
    (widthValid : width = 64 ∨ width = 96 ∨ width = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (Q : P256Point) (nonzero : Q ≠ 0) : PresentationEnrollmentRegistry (Option (OtherDeviceKey Q)) L width limbs :=
  canonicalRegisteredTargetRegistry widthValid accountIndex deviceIndex separate 0 (fun _ => ⟨1, one_ne_zero⟩) Q nonzero

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)

/-- The six provisioned games use the sampled nonzero target and the ordinary
    exterior SHAKE table, after conditioning on any retained SHA seed. -/
noncomputable def publicProvisionedRegisteredTargetTrials [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
    (pre : ∀ a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps))
    (shakeKeys keys : Finset ByteArray) : EnrollmentTrials :=
  EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
    EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun d : EnrollmentSecret =>
      let Q := d.val • p256Generator
      let registry := canonicalRegisteredTargetRegistry width accountIndex deviceIndex separate expected other Q
        (smul_ne_zero d.property p256Generator_ne_zero)
      (provisionedMultiEnrollmentTrials (profile := profile) registry pg payload keys issuers v parsed encodeNonce
        GT HT valid schemaWidth d.val (exteriorShakeTable shakeKeys e) (fun a => pre a Q)
        (fun st n Q' => padWallet pad (wallet st n Q')) fallback T U V sg seed).named))

noncomputable abbrev publicProvisionedTargetTrials [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (pre : ∀ a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps))
    (shakeKeys keys : Finset ByteArray) : EnrollmentTrials :=
  publicProvisionedRegisteredTargetTrials (profile := profile) pg payload pad issuers v parsed encodeNonce
    GT HT valid schemaWidth width accountIndex deviceIndex separate 0 (fun _ => ⟨1, one_ne_zero⟩)
    pre wallet fallback T U V sg seed shakeKeys keys

/-- A randomly sampled target and any other enrolled credentials use the
    same publicly provisioned issuer and the same ordinary SHA and SHAKE
    oracles. The original signed selector determines target acceptance. -/
theorem public_provisioned_registered_device_authentication [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L)
    (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
    (pre : ∀ a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ (d : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (d.val • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (d : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (d.val • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ (d : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (d.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ d n, (v d n).core.sg = sg)
    (domOK : ∀ d n o, let w := v d n
      w.ok o = true → w.core.domain ((w.scalar 0).statement o) = (issuers d).dom (w.core.pk ((w.scalar 0).statement o)))
    (coreDecoded : ∀ d n o, let w := v d n
      w.ok o = true → w.core.commitments ((w.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded w.codec (w.device.statement o)).coreCommitments)
    (positions : ∀ d k n o, let w := v d n
      w.ok o = true → w.core.pk ((w.scalar 0).statement o) = (issuers d).pk k →
      ∃ len : (w.core.committedIndexes ((w.scalar 0).statement o)).length = coreCount,
        ∀ j, (w.core.committedIndexes ((w.scalar 0).statement o))[(w.codec.request.corePosition j).val]'
          (by simpa only [len] using (w.codec.request.corePosition j).isLt) = deviceIndex j)
    (checkedSelector : ∀ d n o, let w := v d n
      w.ok o = true → (accountIndex, expected) ∈ w.core.disclosed ((w.scalar 0).statement o))
    (framed : ∀ d k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (v d n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps))
    (point : ∀ d k n table sh o l,
      (∀ key digest, ProvisionedEnrollmentSeed.cache seed key = some digest → table key = digest) →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      (∀ key digest, ProvisionedEnrollmentSeed.cache seed key = some digest → table key = digest) →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m → Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true) :
    let registry := canonicalRegisteredTargetRegistry width accountIndex deviceIndex separate expected other
    let actual := mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers read pre wallet
    let p := (adv (runMixedPublic actual (ProvisionedEnrollmentSeed.cache seed))).toReal
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    let recoveryError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
      provisionedMultiEnrollmentCollisionLoss limbs cost roles T U V seed
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    ∃ sf : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, sf ⊆ shakeKeys →
    ∃ hf : Finset ByteArray, ∀ keys : Finset ByteArray, hf ⊆ keys →
      let g := publicProvisionedRegisteredTargetTrials (profile := profile) pg payload pad issuers v parsed encodeNonce
        GT HT valid schemaWidth width accountIndex deviceIndex separate expected other pre wallet fallback T U V sg seed shakeKeys keys
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery recoveryError)).toReal + g.issuer +
        publicError + p / (2^128 : Nat)) := by
  intro registry actual p cost roles recoveryError publicError
  let trials := fun sh (d : EnrollmentSecret) keys =>
    let Q := d.val • p256Generator
    let reg := registry Q (smul_ne_zero d.property p256Generator_ne_zero)
    (provisionedMultiEnrollmentTrials (profile := profile) reg pg payload keys issuers v parsed encodeNonce
      GT HT valid schemaWidth d.val sh (fun a => pre a Q) (fun st n Q' => padWallet pad (wallet st n Q'))
      fallback T U V sg seed).named
  have one : (1 : ℝ) ≤ ((qG + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG)
  have costNonneg : 0 ≤ publicError := by unfold publicError selectedEnrollmentPublicError; positivity
  apply mixedProvisionedTargetAuthentication_average (cfg := cfg) registry payload issuers read pre wallet trials
    _ _ _ _ one (by positivity) costNonneg (ProvisionedEnrollmentSeed.cache seed)
  intro sh d
  let Q := d.val • p256Generator
  let nonzero : Q ≠ 0 := smul_ne_zero d.property p256Generator_ne_zero
  let reg := registry Q nonzero
  have separated : reg.Separates none :=
    canonicalRegisteredTargetRegistry_separates width accountIndex deviceIndex separate expected other Q nonzero
  exact provisioned_multiEnrollment_read_authentication_numeric (profile := profile) reg pg payload pad fits
    issuers original originalParsed v parsed encodeNonce read selected GT HT valid schemaWidth d.val d.property sh
    none separated rfl (fun a => pre a Q) wallet fallback qH qG s (signBudget d) (shaBudget d) (shakeBudget d)
    ht hx T U hb V sg hsg domOK coreDecoded positions checkedSelector framed seed point sound

theorem public_provisioned_chosen_device_authentication [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L)
    (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (pre : ∀ a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ (d : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (d.val • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (d : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (d.val • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ (d : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (d.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ d n, (v d n).core.sg = sg)
    (domOK : ∀ d n o, let w := v d n
      w.ok o = true → w.core.domain ((w.scalar 0).statement o) = (issuers d).dom (w.core.pk ((w.scalar 0).statement o)))
    (coreDecoded : ∀ d n o, let w := v d n
      w.ok o = true → w.core.commitments ((w.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded w.codec (w.device.statement o)).coreCommitments)
    (positions : ∀ d k n o, let w := v d n
      w.ok o = true → w.core.pk ((w.scalar 0).statement o) = (issuers d).pk k →
      ∃ len : (w.core.committedIndexes ((w.scalar 0).statement o)).length = coreCount,
        ∀ j, (w.core.committedIndexes ((w.scalar 0).statement o))[(w.codec.request.corePosition j).val]'
          (by simpa only [len] using (w.codec.request.corePosition j).isLt) = deviceIndex j)
    (checkedSelector : ∀ d n o, let w := v d n
      w.ok o = true → (accountIndex, 0) ∈ w.core.disclosed ((w.scalar 0).statement o))
    (framed : ∀ d k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (v d n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps))
    (point : ∀ d k n table sh o l,
      (∀ key digest, ProvisionedEnrollmentSeed.cache seed key = some digest → table key = digest) →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      (∀ key digest, ProvisionedEnrollmentSeed.cache seed key = some digest → table key = digest) →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m → Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true) :
    let registry := canonicalChosenTargetRegistry width accountIndex deviceIndex separate
    let actual := mixedProvisionedTargetAuthentication (cfg := cfg) registry payload issuers read pre wallet
    let p := (adv (runMixedPublic actual (ProvisionedEnrollmentSeed.cache seed))).toReal
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    let recoveryError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
      provisionedMultiEnrollmentCollisionLoss limbs cost roles T U V seed
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    ∃ sf : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, sf ⊆ shakeKeys →
    ∃ hf : Finset ByteArray, ∀ keys : Finset ByteArray, hf ⊆ keys →
      let g := publicProvisionedTargetTrials (profile := profile) pg payload pad issuers v parsed encodeNonce
        GT HT valid schemaWidth width accountIndex deviceIndex separate pre wallet fallback T U V sg seed shakeKeys keys
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery recoveryError)).toReal + g.issuer +
        publicError + p / (2^128 : Nat)) :=
  public_provisioned_registered_device_authentication (profile := profile) pg payload pad fits issuers
    original originalParsed v parsed encodeNonce read selected GT HT valid schemaWidth width accountIndex deviceIndex
    separate 0 (fun _ => ⟨1, one_ne_zero⟩) pre wallet fallback qH qG s signBudget shaBudget shakeBudget
    ht hx T U hb V sg hsg domOK coreDecoded positions checkedSelector framed seed point sound

/-- Query the schema address first and retain its reply in the same public
    SHA table used to provision the issuer and run the original verifier.
    The six games use this same schema draw, the sampled target, and the
    ordinary lazy SHAKE oracle. -/
theorem public_schema_provisioned_registered_device_authentication [DecidableEq G1] [DecidableEq Tom]
    (address : ByteArray) (outsideBbs : readFirst bbsTag address = none)
    (outsideDevice : readRole limbs cfg.reps address = none)
    (payload : BindingDigest → ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : BindingDigest → Nat → Issuer BLSScalar G1 L)
    (original : ∀ d a, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d a) pg)
    (originalParsed : ∀ d a n, ParsedBindingTail pg (original d a n))
    (v : ∀ d a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d a) pg)
    (parsed : ∀ d a n, ParsedBindingTail pg (v d a n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d a, (issuers d a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d a, (issuers d a).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L)
    (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (expected : BLSScalar) (other : P256Point → {value : BLSScalar // value ≠ expected})
    (pre : ∀ d a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers d a).PK)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d (k : EnrollmentSecret) st n,
      PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ d a n, (v d a n).core.sg = sg)
    (domOK : ∀ d a n o, let w := v d a n
      w.ok o = true → w.core.domain ((w.scalar 0).statement o) = (issuers d a).dom (w.core.pk ((w.scalar 0).statement o)))
    (coreDecoded : ∀ d a n o, let w := v d a n
      w.ok o = true → w.core.commitments ((w.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded w.codec (w.device.statement o)).coreCommitments)
    (positions : ∀ d a k n o, let w := v d a n
      w.ok o = true → w.core.pk ((w.scalar 0).statement o) = (issuers d a).pk k →
      ∃ len : (w.core.committedIndexes ((w.scalar 0).statement o)).length = coreCount,
        ∀ j, (w.core.committedIndexes ((w.scalar 0).statement o))[(w.codec.request.corePosition j).val]'
          (by simpa only [len] using (w.codec.request.corePosition j).isLt) = deviceIndex j)
    (checkedSelector : ∀ d a n o, let w := v d a n
      w.ok o = true → (accountIndex, expected) ∈ w.core.disclosed ((w.scalar 0).statement o))
    (framed : ∀ d a k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (v d a n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (v d a n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (point : ∀ d a k n table sh o l,
      table address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (payload d) issuerDomainTag)) →
      registeredScore (profile := profile) pg (v d a n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v d a n) table sh (parsed d a n) (o,padAnswer table pad),l) =
      selected d a k n (fixedObservation (profile := profile) pg (original d a n) table sh (originalParsed d a n) o,l))
    (sound : ∀ d a k n table sh o l m,
      table address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (payload d) issuerDomainTag)) →
      evalVerifierReads table sh (read d a ((issuers d a).pk k) n o) = some m → Signing.MessageFresh l m →
      selected d a k n (fixedObservation (profile := profile) pg (original d a n) table sh (originalParsed d a n) o,l) = true) :
    let registry := canonicalRegisteredTargetRegistry width accountIndex deviceIndex separate expected other
    let mixed := fun d => mixedProvisionedTargetAuthentication (cfg := cfg) registry
      (payload d) (issuers d) (read d) (pre d) (wallet d)
    let p := (adv (runMixedPublic (MixedPublicReads.query (.inl (.inr address)) >>= mixed) (fun _ => none))).toReal
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    let recoveryError := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
      provisionedEnrollmentCollisionLossFromOne limbs cost roles T U V
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    ∃ sf : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, sf ⊆ shakeKeys →
    ∃ hf : Finset ByteArray, ∀ keys : Finset ByteArray, hf ⊆ keys →
      let g := EnrollmentTrials.average ($ᵗ BindingDigest) (fun d =>
        publicProvisionedRegisteredTargetTrials (profile := profile) pg (payload d) pad (issuers d) (v d) (parsed d) encodeNonce
          GT HT valid schemaWidth width accountIndex deviceIndex separate expected other (pre d) (wallet d) fallback T U V sg
          (some ⟨address, d, outsideBbs, outsideDevice⟩) shakeKeys keys)
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery recoveryError)).toReal + g.issuer +
        publicError + p / (2^128 : Nat)) := by
  intro registry mixed p cost roles recoveryError publicError
  let seed := fun d : BindingDigest => (⟨address, d, outsideBbs, outsideDevice⟩ : ProvisionedEnrollmentSeed limbs cfg.reps)
  let trials := fun d shakeKeys keys => publicProvisionedRegisteredTargetTrials (profile := profile) pg (payload d) pad
    (issuers d) (v d) (parsed d) encodeNonce GT HT valid schemaWidth width accountIndex deviceIndex separate expected other
    (pre d) (wallet d) fallback T U V sg (some (seed d)) shakeKeys keys
  have one : (1 : ℝ) ≤ ((qG + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG)
  have costNonneg : 0 ≤ publicError := by unfold publicError selectedEnrollmentPublicError; positivity
  apply queriedSchema_public_quadratic address mixed trials _ _ _ _ one (by positivity) costNonneg
  intro d
  have initialized : ProvisionedEnrollmentSeed.cache (some (seed d)) address = some d := by
    simp [ProvisionedEnrollmentSeed.cache, seed]
  exact public_provisioned_registered_device_authentication (profile := profile) pg (payload d) pad fits (issuers d)
    (original d) (originalParsed d) (v d) (parsed d) encodeNonce (read d) (selected d) GT HT valid schemaWidth
    width accountIndex deviceIndex separate expected other (pre d) (wallet d) fallback qH qG s (signBudget d) (shaBudget d) (shakeBudget d)
    ht hx T U hb V sg (hsg d) (domOK d) (coreDecoded d) (positions d) (checkedSelector d) (framed d) (some (seed d))
    (fun a k n table sh o l cache domain => point d a k n table sh o l (cache address d initialized) domain)
    (fun a k n table sh o l m cache domain => sound d a k n table sh o l m (cache address d initialized) domain)

theorem public_schema_provisioned_chosen_device_authentication [DecidableEq G1] [DecidableEq Tom]
    (address : ByteArray) (outsideBbs : readFirst bbsTag address = none)
    (outsideDevice : readRole limbs cfg.reps address = none)
    (payload : BindingDigest → ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : BindingDigest → Nat → Issuer BLSScalar G1 L)
    (original : ∀ d a, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d a) pg)
    (originalParsed : ∀ d a n, ParsedBindingTail pg (original d a n))
    (v : ∀ d a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d a) pg)
    (parsed : ∀ d a n, ParsedBindingTail pg (v d a n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d a, (issuers d a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d a, (issuers d a).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L)
    (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (pre : ∀ d a Q, Pre (Id := Option (OtherDeviceKey Q)) (G1 := G1) (L := L) (State := State) (issuers d a).PK)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d (k : EnrollmentSecret) st n,
      PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ d a n, (v d a n).core.sg = sg)
    (domOK : ∀ d a n o, let w := v d a n
      w.ok o = true → w.core.domain ((w.scalar 0).statement o) = (issuers d a).dom (w.core.pk ((w.scalar 0).statement o)))
    (coreDecoded : ∀ d a n o, let w := v d a n
      w.ok o = true → w.core.commitments ((w.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded w.codec (w.device.statement o)).coreCommitments)
    (positions : ∀ d a k n o, let w := v d a n
      w.ok o = true → w.core.pk ((w.scalar 0).statement o) = (issuers d a).pk k →
      ∃ len : (w.core.committedIndexes ((w.scalar 0).statement o)).length = coreCount,
        ∀ j, (w.core.committedIndexes ((w.scalar 0).statement o))[(w.codec.request.corePosition j).val]'
          (by simpa only [len] using (w.codec.request.corePosition j).isLt) = deviceIndex j)
    (checkedSelector : ∀ d a n o, let w := v d a n
      w.ok o = true → (accountIndex, 0) ∈ w.core.disclosed ((w.scalar 0).statement o))
    (framed : ∀ d a k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (v d a n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (v d a n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (point : ∀ d a k n table sh o l,
      table address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (payload d) issuerDomainTag)) →
      registeredScore (profile := profile) pg (v d a n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v d a n) table sh (parsed d a n) (o,padAnswer table pad),l) =
      selected d a k n (fixedObservation (profile := profile) pg (original d a n) table sh (originalParsed d a n) o,l))
    (sound : ∀ d a k n table sh o l m,
      table address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (payload d) issuerDomainTag)) →
      evalVerifierReads table sh (read d a ((issuers d a).pk k) n o) = some m → Signing.MessageFresh l m →
      selected d a k n (fixedObservation (profile := profile) pg (original d a n) table sh (originalParsed d a n) o,l) = true) :
    let registry := canonicalChosenTargetRegistry width accountIndex deviceIndex separate
    let mixed := fun d => mixedProvisionedTargetAuthentication (cfg := cfg) registry
      (payload d) (issuers d) (read d) (pre d) (wallet d)
    let p := (adv (runMixedPublic (MixedPublicReads.query (.inl (.inr address)) >>= mixed) (fun _ => none))).toReal
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    let recoveryError := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
      provisionedEnrollmentCollisionLossFromOne limbs cost roles T U V
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    ∃ sf : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, sf ⊆ shakeKeys →
    ∃ hf : Finset ByteArray, ∀ keys : Finset ByteArray, hf ⊆ keys →
      let g := EnrollmentTrials.average ($ᵗ BindingDigest) (fun d =>
        publicProvisionedTargetTrials (profile := profile) pg (payload d) pad (issuers d) (v d) (parsed d) encodeNonce
          GT HT valid schemaWidth width accountIndex deviceIndex separate (pre d) (wallet d) fallback T U V sg
          (some ⟨address, d, outsideBbs, outsideDevice⟩) shakeKeys keys)
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery recoveryError)).toReal + g.issuer +
        publicError + p / (2^128 : Nat)) :=
  public_schema_provisioned_registered_device_authentication (profile := profile) pg address outsideBbs outsideDevice
    payload pad fits issuers original originalParsed v parsed encodeNonce read selected GT HT valid schemaWidth
    width accountIndex deviceIndex separate 0 (fun _ => ⟨1, one_ne_zero⟩) pre wallet fallback qH qG s
    signBudget shaBudget shakeBudget ht hx T U hb V sg hsg domOK coreDecoded positions checkedSelector framed point sound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

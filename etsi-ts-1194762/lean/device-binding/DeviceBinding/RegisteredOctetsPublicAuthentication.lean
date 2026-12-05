-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredOctetsPublicExperiment
import DeviceBinding.RegisteredAccountAuthentication
import DeviceBinding.RegisteredSchemaAverage

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket MultiEnrollmentPreNonce ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)

/-- The six games share the actual public OCTETS registration, issuer domain,
    sampled target key and exterior SHAKE function. -/
noncomputable def publicRegisteredOctetsTargetTrials [DecidableEq G1] [DecidableEq Tom]
    (word payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : (BLSScalar × Nat) → Issuer BLSScalar G1 L)
    (v : ∀ a, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers a) pg)
    (parsed : ∀ a n, ParsedBindingTail pg (v a n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L) (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (pre : ∀ a Q, Pre (Id := Option (OtherRegisteredAccount Q a.1)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : (BLSScalar × Nat) → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) (seed : ProvisionedEnrollmentSeed limbs cfg.reps)
    (shakeKeys keys : Finset ByteArray) : EnrollmentTrials :=
  EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
    EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun d : EnrollmentSecret =>
      let Q := d.val • p256Generator
      let registry := canonicalRegisteredOctetsAccountRegistry width accountIndex deviceIndex separate Q
        (smul_ne_zero d.property p256Generator_ne_zero)
      (registeredAccountTrials (profile := profile) registry pg word payload keys issuers v parsed encodeNonce
        GT HT valid schemaWidth d.val (exteriorShakeTable shakeKeys e) (fun a => pre a Q)
        (fun a st n Q' => padWallet pad (wallet a st n Q')) fallback T U V sg seed).named))

/-- The original public experiment maps the registered OCTETS word and
    provisions the issuer on its actual retained SHA table. The randomized
    target and other registered devices use that same issuer. -/
theorem public_registered_octets_device_authentication [DecidableEq G1] [DecidableEq Tom]
    (word payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : (BLSScalar × Nat) → Issuer BLSScalar G1 L)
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
    (pre : ∀ a Q, Pre (Id := Option (OtherRegisteredAccount Q a.1)) (G1 := G1) (L := L) (State := State) (issuers a).PK)
    (wallet : (BLSScalar × Nat) → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ a (d : EnrollmentSecret) st n, IsQueryBoundP (wallet a st n (d.val • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ a (d : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet a st n (d.val • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ a (d : EnrollmentSecret) st n, IsQueryBoundP (wallet a st n (d.val • p256Generator)) asksShake qG)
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
      w.ok o = true → (accountIndex, d.1) ∈ w.core.disclosed ((w.scalar 0).statement o))
    (framed : ∀ d k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (v d n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (seed : ProvisionedEnrollmentSeed limbs cfg.reps)
    (point : ∀ d k n table sh o l,
      (∀ key digest, ProvisionedEnrollmentSeed.cache (some seed) key = some digest → table key = digest) →
      d = run (registeredAccountRead word payload) table →
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      (∀ key digest, ProvisionedEnrollmentSeed.cache (some seed) key = some digest → table key = digest) →
      d = run (registeredAccountRead word payload) table →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m → Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true) :
    let registry := canonicalRegisteredOctetsAccountRegistry width accountIndex deviceIndex separate
    let actual := mixedRegisteredOctetsTargetAuthentication (cfg := cfg) registry word payload issuers read pre wallet
    let p := (adv (runMixedPublic actual (ProvisionedEnrollmentSeed.cache (some seed)))).toReal
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    let recoveryError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
      registeredAccountCollisionLoss limbs cost roles T U V
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    ∃ sf : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, sf ⊆ shakeKeys →
    ∃ hf : Finset ByteArray, ∀ keys : Finset ByteArray, hf ⊆ keys →
      let g := publicRegisteredOctetsTargetTrials (profile := profile) pg word payload pad issuers v parsed encodeNonce
        GT HT valid schemaWidth width accountIndex deviceIndex separate pre wallet fallback T U V sg seed shakeKeys keys
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery recoveryError)).toReal + g.issuer +
        publicError + p / (2^128 : Nat)) := by
  intro registry actual p cost roles recoveryError publicError
  let trials := fun sh (d : EnrollmentSecret) keys =>
    let Q := d.val • p256Generator
    let reg := registry Q (smul_ne_zero d.property p256Generator_ne_zero)
    (registeredAccountTrials (profile := profile) reg pg word payload keys issuers v parsed encodeNonce
      GT HT valid schemaWidth d.val sh (fun a => pre a Q) (fun a st n Q' => padWallet pad (wallet a st n Q'))
      fallback T U V sg seed).named
  have one : (1 : ℝ) ≤ ((qG + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG)
  have costNonneg : 0 ≤ publicError := by unfold publicError selectedEnrollmentPublicError; positivity
  apply mixedRegisteredOctetsTargetAuthentication_average (cfg := cfg) registry word payload issuers read pre wallet trials
    _ _ _ _ one (by positivity) costNonneg (ProvisionedEnrollmentSeed.cache (some seed))
  intro sh d
  let Q := d.val • p256Generator
  let nonzero : Q ≠ 0 := smul_ne_zero d.property p256Generator_ne_zero
  let reg := registry Q nonzero
  have separated (a : BLSScalar × Nat) : (reg a).Separates none :=
    registeredAccountRegistry_separates Q (canonicalDeviceEnrollment cfg.bx width Q nonzero) width
      a.1 accountIndex deviceIndex separate
  exact registered_account_read_authentication_numeric (profile := profile) reg pg word payload pad fits
    issuers original originalParsed v parsed encodeNonce read selected GT HT valid schemaWidth d.val d.property sh
    (fun _ => none) separated (fun _ => rfl) (fun a => pre a Q) wallet fallback qH qG s
    (fun a => signBudget a d) (fun a => shaBudget a d) (fun a => shakeBudget a d)
    ht hx T U hb V sg hsg domOK coreDecoded positions checkedSelector framed seed point sound

/-- Query the schema address first and retain its reply in the same public
    SHA table used to provision the issuer and run the original verifier.
    The six games use this same schema draw, the sampled target, and the
    ordinary lazy SHAKE oracle. -/
theorem public_schema_registered_octets_device_authentication [DecidableEq G1] [DecidableEq Tom]
    (address : ByteArray) (outsideBbs : readFirst bbsTag address = none)
    (outsideDevice : readRole limbs cfg.reps address = none)
    (word payload : BindingDigest → ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : BindingDigest → (BLSScalar × Nat) → Issuer BLSScalar G1 L)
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
    (pre : ∀ d a Q, Pre (Id := Option (OtherRegisteredAccount Q a.1)) (G1 := G1) (L := L) (State := State) (issuers d a).PK)
    (wallet : BindingDigest → (BLSScalar × Nat) → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d a (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d a st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d a (k : EnrollmentSecret) st n,
      PFunctor.FreeM.IsChargeBound (wallet d a st n (k.val • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ d a (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d a st n (k.val • p256Generator)) asksShake qG)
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
      w.ok o = true → (accountIndex, a.1) ∈ w.core.disclosed ((w.scalar 0).statement o))
    (framed : ∀ d a k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (v d a n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (v d a n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (point : ∀ d a k n table sh o l,
      table address = d →
      a = run (registeredAccountRead (word d) (payload d)) table →
      registeredScore (profile := profile) pg (v d a n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v d a n) table sh (parsed d a n) (o,padAnswer table pad),l) =
      selected d a k n (fixedObservation (profile := profile) pg (original d a n) table sh (originalParsed d a n) o,l))
    (sound : ∀ d a k n table sh o l m,
      table address = d →
      a = run (registeredAccountRead (word d) (payload d)) table →
      evalVerifierReads table sh (read d a ((issuers d a).pk k) n o) = some m → Signing.MessageFresh l m →
      selected d a k n (fixedObservation (profile := profile) pg (original d a n) table sh (originalParsed d a n) o,l) = true) :
    let registry := canonicalRegisteredOctetsAccountRegistry width accountIndex deviceIndex separate
    let mixed := fun d => mixedRegisteredOctetsTargetAuthentication (cfg := cfg) registry
      (word d) (payload d) (issuers d) (read d) (pre d) (wallet d)
    let p := (adv (runMixedPublic (MixedPublicReads.query (.inl (.inr address)) >>= mixed) (fun _ => none))).toReal
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    let recoveryError := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
      registeredAccountCollisionLoss limbs cost roles T U V
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    ∃ sf : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, sf ⊆ shakeKeys →
    ∃ hf : Finset ByteArray, ∀ keys : Finset ByteArray, hf ⊆ keys →
      let g := EnrollmentTrials.average ($ᵗ BindingDigest) (fun d =>
        publicRegisteredOctetsTargetTrials (profile := profile) pg (word d) (payload d) pad (issuers d) (v d) (parsed d) encodeNonce
          GT HT valid schemaWidth width accountIndex deviceIndex separate (pre d) (wallet d) fallback T U V sg
          ⟨address, d, outsideBbs, outsideDevice⟩ shakeKeys keys)
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery recoveryError)).toReal + g.issuer +
        publicError + p / (2^128 : Nat)) := by
  intro registry mixed p cost roles recoveryError publicError
  let seed := fun d : BindingDigest => (⟨address, d, outsideBbs, outsideDevice⟩ : ProvisionedEnrollmentSeed limbs cfg.reps)
  let trials := fun d shakeKeys keys => publicRegisteredOctetsTargetTrials (profile := profile) pg (word d) (payload d) pad
    (issuers d) (v d) (parsed d) encodeNonce GT HT valid schemaWidth width accountIndex deviceIndex separate
    (pre d) (wallet d) fallback T U V sg (seed d) shakeKeys keys
  have one : (1 : ℝ) ≤ ((qG + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG)
  have costNonneg : 0 ≤ publicError := by unfold publicError selectedEnrollmentPublicError; positivity
  apply queriedSchema_public_quadratic address mixed trials _ _ _ _ one (by positivity) costNonneg
  intro d
  have initialized : ProvisionedEnrollmentSeed.cache (some (seed d)) address = some d := by
    simp [ProvisionedEnrollmentSeed.cache, seed]
  exact public_registered_octets_device_authentication (profile := profile) pg (word d) (payload d) pad fits (issuers d)
    (original d) (originalParsed d) (v d) (parsed d) encodeNonce (read d) (selected d) GT HT valid schemaWidth
    width accountIndex deviceIndex separate (pre d) (wallet d) fallback qH qG s (signBudget d) (shaBudget d) (shakeBudget d)
    ht hx T U hb V sg (hsg d) (domOK d) (coreDecoded d) (positions d) (checkedSelector d) (framed d) (seed d)
    (fun a k n table sh o l cache domain => point d a k n table sh o l (cache address d initialized) domain)
    (fun a k n table sh o l m cache domain => sound d a k n table sh o l m (cache address d initialized) domain)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

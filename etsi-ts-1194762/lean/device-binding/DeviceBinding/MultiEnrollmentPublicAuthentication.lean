-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentPublicExperiment
import DeviceBinding.MultiEnrollmentAuthentication
import DeviceBinding.RandomEnrollmentRead

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- A relying party selects one enrollment in a registry that also admits other users.
The issuer assigns the signed target selector uniquely to that entry. All public
keys, selectors, and issuer requests are functions of public data. -/
theorem public_registered_target_authentication [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (read : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    {Id : P256Point → Type}
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (target : ∀ Q, Id Q)
    (separates : ∀ Q nz, (registry Q nz).Separates (target Q))
    (targetKey : ∀ Q nz, (registry Q nz).publicKey (target Q) = Q)
    (pre : ∀ Q : P256Point, MultiEnrollmentPreNonce.Pre (Id := Id Q)
      (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (k.val • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ Q nz k n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = (registry Q nz).deviceIndex j)
    (checkedSelector : ∀ Q nz n o, let v := verifier n
      v.ok o = true → ((registry Q nz).selectorIndex, (registry Q nz).selector (target Q)) ∈
        v.core.disclosed ((v.scalar 0).statement o))
    (framed : ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (sound : ∀ k n table sh o l m,
      evalVerifierReads table sh (read (I.pk k) n o) = some m → Signing.MessageFresh l m →
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier n) table sh (parsed n) o,l) = true) :
    let roles := Fintype.card (PARoles profile)
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let err := selectedEnrollmentRecoveryError limbs cost roles s T U V
    let extra := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    let p := (adv (runMixedPublic (mixedTargetAuthentication (cfg := cfg) registry I read pre wallet) (fun _ => none))).toReal
    ∃ sf : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, sf ⊆ shakeKeys →
    ∃ hf : Finset ByteArray, ∀ shaKeys : Finset ByteArray, hf ⊆ shaKeys →
      let g := EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
          let pub := k.val • p256Generator
          multiEnrollmentTrials (profile := profile) pg verifier
            (registry pub (smul_ne_zero k.property p256Generator_ne_zero)) parsed encodeNonce GT HT valid
            schemaWidth shaKeys k.val (exteriorShakeTable shakeKeys e) (pre pub) wallet fallback T U V sg))
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + extra + p / (2^128 : Nat)) := by
  intro roles cost err extra p
  apply mixedTargetAuthentication_average (cfg := cfg) registry I read pre wallet
    (fun sh k keys => multiEnrollmentTrials (profile := profile) pg verifier
      (registry (k.val • p256Generator) (smul_ne_zero k.property p256Generator_ne_zero)) parsed encodeNonce
      GT HT valid schemaWidth keys k.val sh (pre (k.val • p256Generator)) wallet fallback T U V sg)
    ((qG+1 : Nat) : ℝ) (2^128 : Nat) extra err
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG)) (by positivity)
    (by unfold extra selectedEnrollmentPublicError; positivity) (fun _ => none)
  intro sh k
  let Q := k.val • p256Generator
  have nz : Q ≠ 0 := smul_ne_zero k.property p256Generator_ne_zero
  exact lazy_multiEnrollment_read_authentication (profile := profile) pg verifier parsed encodeNonce read
    indexFits GT HT valid schemaWidth k.val k.property sh (registry Q nz) (target Q)
    (separates Q nz) (targetKey Q nz) (pre Q) wallet fallback qH qG s (signBudget k) (shaBudget k) (shakeBudget k)
    ht hx T U hb V sg hsg domOK coreDecoded (positions Q nz) (checkedSelector Q nz) framed sound


/-- The target is chosen before issuance and receives a fresh nonzero P-256 key.
The same BBS issuer may issue at any other nonidentity P-256 key. The original
reader enforces a signed target selector and tests the returned message against
the honest target device's original signing log. Direct SHA and XMD share the
public SHA table; the SHAKE prefix oracle is independently sampled and lazy. -/
theorem public_chosen_device_authentication [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (read : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (accountIndex : Fin L) (deviceIndex : Fin limbs → Fin L)
    (separate : ∀ j, accountIndex ≠ deviceIndex j)
    (pre : ∀ Q : P256Point, MultiEnrollmentPreNonce.Pre (Id := Option (MultiEnrollmentPreNonce.OtherDeviceKey Q))
      (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (k.val • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ k n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = deviceIndex j)
    (checkedSelector : ∀ n o, let v := verifier n
      v.ok o = true → (accountIndex, 0) ∈
        v.core.disclosed ((v.scalar 0).statement o))
    (framed : ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (sound : ∀ k n table sh o l m,
      evalVerifierReads table sh (read (I.pk k) n o) = some m → Signing.MessageFresh l m →
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier n) table sh (parsed n) o,l) = true) :
    let registry := fun (Q : P256Point) (nz : Q ≠ 0) =>
      MultiEnrollmentPreNonce.chosenTargetRegistry Q (canonicalDeviceEnrollment cfg.bx width Q nz)
        width accountIndex deviceIndex separate
    let roles := Fintype.card (PARoles profile)
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let err := selectedEnrollmentRecoveryError limbs cost roles s T U V
    let extra := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    let p := (adv (runMixedPublic (mixedTargetAuthentication (cfg := cfg) registry I read pre wallet) (fun _ => none))).toReal
    ∃ sf : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, sf ⊆ shakeKeys →
    ∃ hf : Finset ByteArray, ∀ shaKeys : Finset ByteArray, hf ⊆ shaKeys →
      let g := EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
          let pub := k.val • p256Generator
          multiEnrollmentTrials (profile := profile) pg verifier
            (registry pub (smul_ne_zero k.property p256Generator_ne_zero)) parsed encodeNonce GT HT valid
            schemaWidth shaKeys k.val (exteriorShakeTable shakeKeys e) (pre pub) wallet fallback T U V sg))
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + extra + p / (2^128 : Nat)) := by
  intro registry roles cost err extra p
  exact public_registered_target_authentication (profile := profile) pg verifier parsed encodeNonce read
    indexFits GT HT valid schemaWidth registry (fun _ => none)
    (fun Q nz => MultiEnrollmentPreNonce.chosenTargetRegistry_separates Q _ width accountIndex deviceIndex separate)
    (fun _ _ => rfl) pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V sg
    hsg domOK coreDecoded (fun _ _ => positions) (fun _ _ => checkedSelector) framed sound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DerivedAuxBudget
import DeviceBinding.DerivedNativeVerify
import DeviceBinding.PreNonceKeyAverage

/-! # Registered native authentication at separate ideal device oracles -/

namespace DeviceBinding.CanonicalFourSlot

open OracleComp OracleSpec ENNReal Socket Star
open DeviceBinding.DerivedAuxiliary

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- The device root is keyed by the full logical pair used by the typed verifier.
The scalar port and ECDSA signing port have their own addresses. -/
abbrev SeparateDeviceProver (limbs reps : ℕ) (Out : Type) :=
  P256Point → OracleComp
    (Source LogicalDeviceKey BindingDigest (DeviceDerivationAddress limbs reps) FieldWord
      (SignedAuxSpec (ByteArray × ByteArray) P256Scalar ByteArray)) Out

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : ℕ} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom] [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (messageHash : ByteArray → P256Scalar) (GT HT : Tom)

/-- Restore the discarded raw coordinates internally. The cache and all forwarded
signature requests belong to the unchanged typed native prover interface. -/
noncomputable def restoreSeparateDeviceProver (valid : cfg.Valid)
    (P : SeparateDeviceProver limbs cfg.reps Out) :
    PreNonceProver profile limbs cfg.reps cfg.bc Out := by
  let h : cfg.bc ≤ 384 := valid.challengeMax.trans (by decide)
  letI := Signing.sampleableDiscardedDeviceBits profile limbs cfg.reps cfg.bc h
  exact fun Q => Signing.restoreRawTuple (Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc h)
    (forward (P Q))

theorem restoreSeparateDeviceProver_budget (valid : cfg.Valid)
    (P : SeparateDeviceProver limbs cfg.reps Out) (Q : P256Point) (qH qS per : ℕ)
    (hH : IsQueryBoundP (P Q) (fun t => baseCost rootCost t = true) qH)
    (hS : IsQueryBoundP (P Q) (fun t => auxCost (fun a => a matches .inl _) t = true) qS)
    (hp : IsQueryBoundP (P Q) (fun t => auxCost Sum.isRight t = true) per) :
    (IsQueryBoundP (restoreSeparateDeviceProver (profile := profile) valid P Q)
      (fun t => Signing.isSignedNativeMixedQuery t = true) (qH + qS)) ∧
    (IsQueryBoundP (restoreSeparateDeviceProver (profile := profile) valid P Q)
      (fun t => t.isRight = true) per) := by
  let h : cfg.bc ≤ 384 := valid.challengeMax.trans (by decide)
  let _ := Signing.sampleableDiscardedDeviceBits profile limbs cfg.reps cfg.bc h
  constructor
  · unfold restoreSeparateDeviceProver
    apply Signing.restoreRawTuple_publicBudget_add _ _ qH qS
    · refine (isQueryBoundP_congr_pred (p' := fun t => targetRootCost t = true) ?_).2
        (forward_root_budget _ qH hH)
      rintro ((n | h) | a) <;> rfl
    · refine (isQueryBoundP_congr_pred (p' := fun t => auxCost (fun a => a matches .inl _) t = true) ?_).2
        (forward_aux_budget _ _ qS hS)
      rintro ((n | h) | (s | m)) <;> rfl
  · unfold restoreSeparateDeviceProver
    apply Signing.restoreRawTuple_signingBudget
    refine (isQueryBoundP_congr_pred (p' := fun t => auxCost Sum.isRight t = true) ?_).2
      (forward_aux_budget _ _ per hp)
    rintro ((n | h) | (s | m)) <;> rfl

variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

private def separateScalarKey (i : Fin 3) (o : Out) : ByteArray × ByteArray :=
  let s := (v.scalar i).statement o
  (scalarKey i ((v.scalar i).payload s ((v.scalar i).fs.firstMsg s ((v.scalar i).proof o)))).elim
    id (fun _ => (ByteArray.empty, ByteArray.empty))

private def separateRootKey (o : Out) : LogicalDeviceKey :=
  v.codec.hashIn (v.device.statement o) (v.device.first o)

omit [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq G1] [DecidableEq Tom] in
private theorem separateKeys_eq :
    mixedKeys (separateScalarKey pg v) (separateRootKey pg v) = keys v.codec v.scalar v.device := by
  funext i o
  fin_cases i <;> rfl

private noncomputable def separateAccept (k : I.K) (schemaWidth : ℕ) (nonceBytes : ByteArray) :
    Out → Signing.Log P256Scalar ByteArray → (Fin 4 → Nat ⊕ DeviceAnswer profile limbs cfg.reps cfg.bc) → Bool :=
  fun o log =>
    nativeAccepts (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok
      (fun o => (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).nonce = nonceBytes ∧
        DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
        Signing.MessageFresh log (signingTarget v.device o).message ∧ v.core.pk ((v.scalar 0).statement o) = I.pk k) o

/-- The registered original trial uses independent ideal root, raw derivation,
and scalar caches and the physical randomized signing oracle. -/
noncomputable def separatePreNonceNativeVerify (valid : cfg.Valid)
    (P : SeparateDeviceProver limbs cfg.reps Out) (secret : P256Scalar)
    (k : I.K) (schemaWidth : ℕ) (nonceBytes : ByteArray) : ProbComp Bool :=
  let e := Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc (valid.challengeMax.trans (by decide))
  Signing.deviceRun p256XModOrder p256Generator messageHash secret
    (separateSignedVerify (separateScalarKey pg v) (separateRootKey pg v) (P (secret • p256Generator))
      (nativeScore e (separateAccept (profile := profile) pg messageHash GT HT v k schemaWidth nonceBytes)))

omit [DecidableEq G1] [DecidableEq Tom] in
theorem separatePreNonceNativeVerify_le (valid : cfg.Valid)
    (P : SeparateDeviceProver limbs cfg.reps Out) (secret : P256Scalar)
    (k : I.K) (schemaWidth : ℕ) (nonceBytes : ByteArray) (qH qG : ℕ)
    (hH : IsQueryBoundP (P (secret • p256Generator)) (fun t => baseCost rootCost t = true) qH)
    (hG : IsQueryBoundP (P (secret • p256Generator)) (fun t => baseCost derivationCost t = true) qG) :
    Pr{let b ← (separatePreNonceNativeVerify (profile := profile) pg messageHash GT HT v valid
      P secret k schemaWidth nonceBytes)}[b = true] ≤
      Pr{let b ← (preNonceNativeVerify (profile := profile) pg messageHash GT HT v
        (restoreSeparateDeviceProver (profile := profile) valid P) secret k schemaWidth nonceBytes)}[b = true] +
      ((qH + 1) * (qH + 1 + qG) : ℝ≥0∞) / Fintype.card BindingDigest := by
  let h : cfg.bc ≤ 384 := valid.challengeMax.trans (by decide)
  let _ := Signing.sampleableDiscardedDeviceBits profile limbs cfg.reps cfg.bc h
  have he := separateNativeVerify_le p256XModOrder p256Generator messageHash secret
    (Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc h)
    (separateScalarKey pg v) (separateRootKey pg v) (P (secret • p256Generator))
    (separateAccept (profile := profile) pg messageHash GT HT v k schemaWidth nonceBytes)
    qH qG hH hG
  rw [separateKeys_eq] at he
  exact he

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc

/-- The random-key pre-issuance theorem with a separate ideal device root and
raw derivation oracle. The derived loss is paid on the original forward run.
The named break and ECDSA experiments use the translated native provers, the
real pre-nonce issuance log, and the unchanged bounded-replay reduction. -/
theorem randomKeySeparateDeviceAuthentication
    (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (encodeNonce : Nonce ↪ ByteArray) (hNonce : ∀ n, (verifier n).codec.request.nonce = encodeNonce n)
    (k : I.K) (schemaWidth : ℕ) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (hwired : ∀ n, let v := verifier n
      (socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT
        v.ok v.core v.plugins).Wired)
    (hpositions : ∀ n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SeparateDeviceProver limbs cfg.reps Out)
    (qH qG qS T per : ℕ) (hT : 0 < T)
    (hH : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => baseCost rootCost t = true) qH)
    (hG : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => baseCost derivationCost t = true) qG)
    (hS : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => auxCost (fun a => a matches .inl _) t = true) qS)
    (hp : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => auxCost Sum.isRight t = true) per)
    (fallback : ByteArray) :
    let q := qH + qS
    let draw := fun d : {s : P256Scalar // s ≠ 0} =>
      (preNonceDraw I k (d.val • p256Generator) signedIndex
        (signingKeyEnrollment cfg.bx width d).issuedLimbs pre : ProbComp ((State × List (Fin L → BLSScalar)) × Nonce))
    let source := fun d => draw d >>= fun z =>
      separatePreNonceNativeVerify (profile := profile) pg messageHash GT HT (verifier z.2)
        valid (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
    let native := fun st n => restoreSeparateDeviceProver (profile := profile) valid (P st n)
    let breaks := fun d => draw d >>= fun z =>
      preNonceNativeBreak (profile := profile) pg messageHash GT HT (verifier z.2) (native z.1.1 z.2) d.val k
        (enrolledIssuerLog I k (d.val • p256Generator) z.1.2) q
    let adv := preNonceSigningAdversary (profile := profile) pg messageHash GT HT verifier
      k width signedIndex pre native q T fallback
    Pr{let b ← Signing.sampleSigningKey P256Scalar >>= source}[b = true] ≤
      Pr{let b ← Signing.sampleSigningKey P256Scalar >>= breaks}[b = true] +
      (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (T * per : ℕ) * (2 / ((p256Order - 9 : ℕ) : ℝ≥0∞)) +
        (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
      Pr{let b ← Signing.strongForgeExperiment p256XModOrder p256Generator messageHash adv}[b = true] +
      ((qH + 1) * (qH + 1 + qG) : ℝ≥0∞) / Fintype.card BindingDigest := by
  intro q draw source native breaks adv
  let verify := fun d : {s : P256Scalar // s ≠ 0} => draw d >>= fun z =>
    preNonceNativeVerify (profile := profile) pg messageHash GT HT (verifier z.2)
      (native z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
  let gap : ℝ≥0∞ := ((qH + 1) * (qH + 1 + qG) : ℝ≥0∞) / Fintype.card BindingDigest
  have hhop := scoreBind_le_add (Signing.sampleSigningKey P256Scalar) source verify gap (by
    intro d _
    unfold verify source
    exact scoreBind_le_add (draw d) _ _ gap (fun z _ =>
      separatePreNonceNativeVerify_le (profile := profile) pg messageHash GT HT (verifier z.2)
        valid (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2) qH qG
        (hH d z.1.1 z.2) (hG d z.1.1 z.2)))
  have hb (d : {s : P256Scalar // s ≠ 0}) (st : State) (n : Nonce) :=
    restoreSeparateDeviceProver_budget (profile := profile) valid (P st n) (d.val • p256Generator)
      qH qS per (hH d st n) (hS d st n) (hp d st n)
  have h := randomKeyPreNonceNativeAuthentication (profile := profile) pg messageHash GT HT verifier
    encodeNonce hNonce k schemaWidth width signedIndex hwired hpositions pre native q T per hT
    (fun d st n => (hb d st n).1) (fun d st n => (hb d st n).2) fallback
  refine hhop.trans ?_
  exact add_le_add h (le_refl gap)

omit [DecidableEq G1] [DecidableEq Tom] in
/-- The issued-log setup consumes no ECDSA calls. The actual strong adversary
forwards at most one base pass and T complete replay passes. -/
theorem separateDeviceSigningAdversary_budget
    (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SeparateDeviceProver limbs cfg.reps Out)
    (qH qS T per : ℕ) (fallback : ByteArray) (Q : P256Point)
    (hH : ∀ st n, IsQueryBoundP (P st n Q) (fun t => baseCost rootCost t = true) qH)
    (hS : ∀ st n, IsQueryBoundP (P st n Q) (fun t => auxCost (fun a => a matches .inl _) t = true) qS)
    (hp : ∀ st n, IsQueryBoundP (P st n Q) (fun t => auxCost Sum.isRight t = true) per) :
    IsQueryBoundP (preNonceSigningAdversary (profile := profile) pg messageHash GT HT verifier
      k width signedIndex pre (fun st n => restoreSeparateDeviceProver (profile := profile) valid (P st n))
      (qH + qS) T fallback Q) (fun t => t.isRight = true) ((T + 1) * per) := by
  apply preNonceSigningAdversary_budget
  intro st n
  exact (restoreSeparateDeviceProver_budget (profile := profile) valid (P st n) Q qH qS per
    (hH st n) (hS st n) (hp st n)).2

end DeviceBinding.CanonicalFourSlot

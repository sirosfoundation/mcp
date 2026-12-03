-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestNativeVerify
import DeviceBinding.DerivedAuthentication

/-! # The registered native acceptance event with a shared inner digest

The verifier uses the exact candidate bytes from the decoded statement and
the fixed-width tail from the first message. The registered checks use the
original pass's signing log and the representative of the traced inner word.
The statistical hop is made after the existing pre-nonce issuance setup.
-/

namespace DeviceBinding.CanonicalFourSlot

open OracleComp OracleSpec ENNReal Socket Star

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1) (GT HT : Tom)

abbrev SharedDeviceProver (limbs reps : Nat) (Out : Type) :=
  P256Point → OracleComp (InnerDigestNative.Source limbs reps) Out

variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- The canonical first-message reader establishes these fixed widths. The
embedding is checked field by field by `BindingTail.toBytes`. -/
structure ParsedBindingTail where
  tail : Out → BindingTail limbs cfg.reps
  sameBytes : ∀ o, BindingTail.toBytes limbs cfg.reps (tail o) = (v.device.first o).val

private def innerScalarKey (i : Fin 3) (o : Out) : InnerDigestNative.ScalarKey :=
  let s := (v.scalar i).statement o
  (scalarKey i ((v.scalar i).payload s ((v.scalar i).fs.firstMsg s ((v.scalar i).proof o)))).elim
    id (fun _ => (ByteArray.empty, ByteArray.empty))

/-- The canonical verifier uses the exact unsigned message bytes as the
shared digest query and as the freshness key. -/
def innerMessage (o : Out) : ByteArray := (v.device.statement o).val

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The canonical logical key uses exactly the accepted message and tail. -/
theorem innerLogicalKey (parsed : ParsedBindingTail pg v) (o : Out) :
    (innerMessage pg v o, BindingTail.toBytes limbs cfg.reps (parsed.tail o)) =
      v.codec.hashIn (v.device.statement o) (v.device.first o) := by
  rw [parsed.sameBytes]
  rfl

/-- Verify a traced response using precisely its one shared digest word. -/
noncomputable def innerScore (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray)
    (trace : InnerDigestNative.Trace Out limbs cfg.reps) : Bool :=
  let obs := trace.1.1
  let e := Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc (valid.challengeMax.trans (by decide))
  nativeAccepts (profile := profile) v.codec v.scalar v.device p256_order_annihilates
    (fun _ => InnerDigestSigning.p256Representative obs.inner) pg GT HT v.ok
    (fun o => (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).nonce = nonceBytes ∧
      DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
      Signing.MessageFresh trace.2.2 (innerMessage pg v o) ∧ v.core.pk ((v.scalar 0).statement o) = I.pk k)
    obs.output (Fin.lastCases (.inr (e (obs.binding, obs.words)).1) (fun i => .inl (obs.scalars i)))

/-- Original registered verification at ideal shared-inner and raw binding
interfaces during the live P-256 signing pass. -/
noncomputable def sharedPreNonceVerify (valid : cfg.Valid) (parsed : ParsedBindingTail pg v)
    (P : SharedDeviceProver limbs cfg.reps Out) (secret : P256Scalar)
    (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray) : ProbComp Bool :=
  innerScore (profile := profile) pg GT HT v valid k schemaWidth nonceBytes <$>
    InnerDigestNative.original secret (P (secret • p256Generator)) (innerScalarKey pg v) (innerMessage pg v) parsed.tail

/-- The same registered score after changing to pointwise logical roots.
Sampling and caching of the actual inner digests remain in the experiment. -/
noncomputable def logicalPreNonceVerify (valid : cfg.Valid) (parsed : ParsedBindingTail pg v)
    (P : SharedDeviceProver limbs cfg.reps Out) (secret : P256Scalar)
    (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray) : ProbComp Bool :=
  innerScore (profile := profile) pg GT HT v valid k schemaWidth nonceBytes <$>
    (Prod.fst <$> (simulateQ InnerDigestLogical.logical
      (InnerDigestNative.signedProgram secret (P (secret • p256Generator)) (innerScalarKey pg v)
        (innerMessage pg v) parsed.tail)).run InnerDigestLogical.LogicalState.empty)

/-- The registered live verifier pays the statistical gap for the original
pass. Both events use the same complete pass log and registration score. -/
theorem sharedPreNonceVerify_le_logical (valid : cfg.Valid) (parsed : ParsedBindingTail pg v)
    (P : SharedDeviceProver limbs cfg.reps Out) (secret : P256Scalar)
    (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray) (qMsg qBinding : Nat)
    (hm : IsQueryBoundP (P (secret • p256Generator))
      (fun t => InnerDigestNative.bridgeCost (limbs := limbs) (reps := cfg.reps) true t = true) qMsg)
    (hb : IsQueryBoundP (P (secret • p256Generator))
      (fun t => InnerDigestNative.bridgeCost (limbs := limbs) (reps := cfg.reps) false t = true) qBinding) :
    Pr{let b ← sharedPreNonceVerify (profile := profile) pg GT HT v valid parsed P secret k schemaWidth nonceBytes}[b = true] ≤
      Pr{let b ← logicalPreNonceVerify (profile := profile) pg GT HT v valid parsed P secret k schemaWidth nonceBytes}[b = true] +
      ((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : ℝ≥0∞) / Fintype.card BindingDigest := by
  simpa only [sharedPreNonceVerify, logicalPreNonceVerify, prEvent_norm] using
    InnerDigestNative.original_le_logical secret (P (secret • p256Generator)) (innerScalarKey pg v)
      (innerMessage pg v) parsed.tail qMsg qBinding hm hb
      (fun trace => innerScore (profile := profile) pg GT HT v valid k schemaWidth nonceBytes trace = true)

/-- The inner-digest loss is charged once under random enrollment and the
actual pre-nonce issuance/setup computation. -/
theorem randomKeySharedPreNonceVerify_le_logical
    (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n))
    (encodeNonce : Nonce ↪ ByteArray) (k : I.K) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out) (qMsg qBinding : Nat)
    (hm : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.bridgeCost (limbs := limbs) (reps := cfg.reps) true t = true) qMsg)
    (hb : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.bridgeCost (limbs := limbs) (reps := cfg.reps) false t = true) qBinding) :
    let draw := fun d : {s : P256Scalar // s ≠ 0} =>
      (preNonceDraw I k (d.val • p256Generator) signedIndex (signingKeyEnrollment cfg.bx width d).issuedLimbs pre :
        ProbComp ((State × List (Fin L → BLSScalar)) × Nonce))
    let source := fun d => draw d >>= fun z =>
      sharedPreNonceVerify (profile := profile) pg GT HT (verifier z.2) valid (parsed z.2)
        (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
    let logical := fun d => draw d >>= fun z =>
      logicalPreNonceVerify (profile := profile) pg GT HT (verifier z.2) valid (parsed z.2)
        (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
    Pr{let b ← Signing.sampleSigningKey P256Scalar >>= source}[b = true] ≤
      Pr{let b ← Signing.sampleSigningKey P256Scalar >>= logical}[b = true] +
      ((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : ℝ≥0∞) / Fintype.card BindingDigest := by
  intro draw source logical
  let gap : ℝ≥0∞ := ((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : ℝ≥0∞) / Fintype.card BindingDigest
  refine DerivedAuxiliary.scoreBind_le_add (Signing.sampleSigningKey P256Scalar) source logical gap (fun d _ => ?_)
  exact DerivedAuxiliary.scoreBind_le_add (draw d) _ _ gap (fun z _ =>
    sharedPreNonceVerify_le_logical (profile := profile) pg GT HT (verifier z.2) valid (parsed z.2)
      (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2) qMsg qBinding
      (hm d z.1.1 z.2) (hb d z.1.1 z.2))

/-- The actual native signing adversary behind the fixed-digest translation
preserves the base pass plus capped complete replay budget. -/
theorem forwardedSharedDigestSigningAdversary_budget
    (valid : cfg.Valid) (digests : ByteArray → BindingDigest)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out)
    (qBinding qScalar T per : Nat) (fallback : ByteArray) (Q : P256Point)
    (hB : ∀ st n, IsQueryBoundP (P st n Q)
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .binding t = true) qBinding)
    (hS : ∀ st n, IsQueryBoundP (P st n Q)
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .scalar t = true) qScalar)
    (hp : ∀ st n, IsQueryBoundP (P st n Q)
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .signing t = true) per) :
    let P' := fun st n Q => InnerDigestNative.forward digests (P st n Q)
    let hash := InnerDigestSigning.p256Representative ∘ digests
    IsQueryBoundP (preNonceSigningAdversary (profile := profile) pg hash GT HT verifier
      k width signedIndex pre (fun st n => restoreSeparateDeviceProver (profile := profile) valid (P' st n))
      (qBinding + qScalar) T fallback Q) (fun t => t.isRight = true) ((T + 1) * per) := by
  intro P' hash
  apply separateDeviceSigningAdversary_budget (profile := profile) pg hash GT HT valid verifier
    k width signedIndex pre P' qBinding qScalar T per fallback Q
  · intro st n
    have h := InnerDigestNative.forward_budget digests (P st n Q) .binding qBinding (hB st n)
    refine (isQueryBoundP_congr_pred (p' := fun t => InnerDigestNative.targetCost (limbs := limbs) (reps := cfg.reps) .binding t = true) ?_).2 h
    rintro (((i | key) | derivation) | (scalar | msg)) <;> rfl
  · intro st n
    have h := InnerDigestNative.forward_budget digests (P st n Q) .scalar qScalar (hS st n)
    refine (isQueryBoundP_congr_pred (p' := fun t => InnerDigestNative.targetCost (limbs := limbs) (reps := cfg.reps) .scalar t = true) ?_).2 h
    rintro (((i | key) | derivation) | (scalar | msg)) <;> rfl
  · intro st n
    have h := InnerDigestNative.forward_budget digests (P st n Q) .signing per (hp st n)
    refine (isQueryBoundP_congr_pred (p' := fun t => InnerDigestNative.targetCost (limbs := limbs) (reps := cfg.reps) .signing t = true) ?_).2 h
    rintro (((i | key) | derivation) | (scalar | msg)) <;> rfl

end DeviceBinding.CanonicalFourSlot

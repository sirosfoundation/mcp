-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestNativeFixed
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
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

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
    let P' : State → Nonce → SeparateDeviceProver limbs cfg.reps Out := fun st n Q => InnerDigestNative.forward digests (P st n Q)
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


private theorem parsedDeviceVerify_congr_hash
    (f g : ByteArray → P256Scalar) (stmt : PublicStatement G1)
    (first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps)
    (words : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc)
    (reply : DeviceResponses stmt.commitments.length cfg.reps)
    (h : f stmt.message = g stmt.message) :
    ParsedDeviceVerify p256_order_annihilates f pg.Y0 pg.Y1 GT HT cfg stmt first words reply ↔
      ParsedDeviceVerify p256_order_annihilates g pg.Y0 pg.Y1 GT HT cfg stmt first words reply := by
  constructor
  · intro hv
    exact ⟨hv.bitsFromRequest, hv.bitsAllowed, hv.validTransferConfig, hv.viewCount, hv.noncePointFinite,
      by simpa only [← h] using hv.messageHashNonzero, hv.nonceXNonzero,
      by simpa only [← h] using hv.linkCheck, hv.transferChecks, hv.onCurveCheck, hv.smChecks⟩
  · intro hv
    exact ⟨hv.bitsFromRequest, hv.bitsAllowed, hv.validTransferConfig, hv.viewCount, hv.noncePointFinite,
      by simpa only [h] using hv.messageHashNonzero, hv.nonceXNonzero,
      by simpa only [h] using hv.linkCheck, hv.transferChecks, hv.onCurveCheck, hv.smChecks⟩

private theorem nativeAccepts_congr_hash (f g : ByteArray → P256Scalar) (o : Out)
    (replies : Fin 4 → Nat ⊕ DeviceAnswer profile limbs cfg.reps cfg.bc) (admissible : Out → Prop)
    (h : f (innerMessage pg v o) = g (innerMessage pg v o)) :
    nativeAccepts (profile := profile) v.codec v.scalar v.device p256_order_annihilates f pg GT HT
        v.ok admissible o replies =
      nativeAccepts (profile := profile) v.codec v.scalar v.device p256_order_annihilates g pg GT HT
        v.ok admissible o replies := by
  classical
  unfold nativeAccepts
  congr 1
  apply congrArg (List.all (List.finRange 4))
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · let i : Fin 4 := Fin.last 3
    change nativeCheckAt _ _ _ _ f _ _ _ i o (replies i) = nativeCheckAt _ _ _ _ g _ _ _ i o (replies i)
    cases hr : replies i with
    | inl a => rfl
    | inr a =>
      let stmt := v.codec.nativeStatement (v.device.statement o) cfg.bx
      let body : ParsedDeviceBody G1 Tom limbs cfg.reps :=
        ⟨v.codec.nativeFirst (v.device.statement o) (v.device.first o), v.device.response o⟩
      change decide (nativeDeviceChecks p256_order_annihilates f pg GT HT stmt (body, a)) =
        decide (nativeDeviceChecks p256_order_annihilates g pg GT HT stmt (body, a))
      have he : nativeDeviceChecks p256_order_annihilates f pg GT HT stmt (body, a) ↔
          nativeDeviceChecks p256_order_annihilates g pg GT HT stmt (body, a) := by
        unfold nativeDeviceChecks
        exact parsedDeviceVerify_congr_hash pg GT HT f g stmt.val _ _ _ h
      by_cases good : nativeDeviceChecks p256_order_annihilates f pg GT HT stmt (body, a)
      · have good' := he.mp good
        simp [good, good']
      · have good' := mt he.mpr good
        simp [good, good']

/-- The guarded score at a fixed message table is the native verifier score
when the trace contains that table's digest for the exact candidate bytes. -/
theorem innerScore_fixed (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray)
    (digests : ByteArray → BindingDigest) (trace : InnerDigestNative.Trace Out limbs cfg.reps)
    (hd : trace.1.1.inner = digests (innerMessage pg v trace.1.1.output)) :
    let obs := trace.1.1
    let e := Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc (valid.challengeMax.trans (by decide))
    innerScore (profile := profile) pg GT HT v valid k schemaWidth nonceBytes trace =
      nativeAccepts (profile := profile) v.codec v.scalar v.device p256_order_annihilates
        (InnerDigestSigning.p256Representative ∘ digests) pg GT HT v.ok
        (fun o => (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).nonce = nonceBytes ∧
          DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
          Signing.MessageFresh trace.2.2 (signingTarget v.device o).message ∧ v.core.pk ((v.scalar 0).statement o) = I.pk k)
        obs.output (Fin.lastCases (.inr (e (obs.binding, obs.words)).1) (fun i => .inl (obs.scalars i))) := by
  dsimp only [innerScore]
  apply nativeAccepts_congr_hash
  simpa only [Function.comp_apply] using congrArg InnerDigestSigning.p256Representative hd


/-- The scored logical original at a fixed table agrees with the existing
pre-nonce separate-device verifier on the forwarded raw prover. -/
theorem scoredFixedRegistered_eq_separate (valid : cfg.Valid) (parsed : ParsedBindingTail pg v)
    (digests : ByteArray → BindingDigest) (P : SharedDeviceProver limbs cfg.reps Out)
    (secret : P256Scalar) (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray) :
    innerScore (profile := profile) pg GT HT v valid k schemaWidth nonceBytes <$>
        simulateQ (Signing.Table.fixed digests) (InnerDigestLogical.withDigest
          (InnerDigestNative.signedProgram secret (P (secret • p256Generator)) (innerScalarKey pg v)
            (innerMessage pg v) parsed.tail)) =
      separatePreNonceNativeVerify (profile := profile) pg (InnerDigestSigning.p256Representative ∘ digests)
        GT HT v valid (fun Q => InnerDigestNative.forward digests (P Q)) secret k schemaWidth nonceBytes := by
  let score := fun (obs : InnerDigestNative.Observation Out limbs cfg.reps) (log : Signing.Log P256Scalar ByteArray) =>
    innerScore (profile := profile) pg GT HT v valid k schemaWidth nonceBytes
      ((obs, fun _ => none, fun _ => none), 0, log)
  change (fun (z : InnerDigestNative.Trace Out limbs cfg.reps) => score z.1.1 z.2.2) <$> _ = _
  rw [InnerDigestNative.scoredFixed_eq_baseline]
  let e := Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc (valid.challengeMax.trans (by decide))
  let accept := fun o (log : Signing.Log P256Scalar ByteArray) => nativeAccepts (profile := profile) v.codec v.scalar v.device p256_order_annihilates
    (InnerDigestSigning.p256Representative ∘ digests) pg GT HT v.ok
    (fun o => (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).nonce = nonceBytes ∧
      DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
      Signing.MessageFresh log (signingTarget v.device o).message ∧ v.core.pk ((v.scalar 0).statement o) = I.pk k) o
  have hScore : InnerDigestNative.fixedRawScore digests (innerMessage pg v) score = DerivedAuxiliary.nativeScore e accept := by
    funext z
    rcases z with ⟨⟨⟨o, scalar⟩, pass, scalarCache⟩, rows⟩
    cases rows with
    | nil => rfl
    | cons row rest =>
      obtain ⟨r, words⟩ := row
      exact innerScore_fixed (profile := profile) pg GT HT v valid k schemaWidth nonceBytes digests
        ((⟨o, scalar, digests (innerMessage pg v o), r, words⟩, fun _ => none, fun _ => none), 0, pass.2) rfl
  rw [hScore]
  have hRoot : (fun o => InnerDigestNative.packedKey (innerMessage pg v o, parsed.tail o)) =
      (fun o => v.codec.hashIn (v.device.statement o) (v.device.first o)) := funext (innerLogicalKey pg v parsed)
  rw [hRoot]
  rfl


private noncomputable def registeredDraw (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (d : {s : P256Scalar // s ≠ 0}) : ProbComp ((State × List (Fin L → BLSScalar)) × Nonce) :=
  preNonceDraw I k (d.val • p256Generator) signedIndex (signingKeyEnrollment cfg.bx width d).issuedLimbs pre

/-- The entire registered original experiment from key selection through the
first acceptance verdict, with one open inner-digest table. -/
noncomputable def registeredLogicalOpen (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce ↪ ByteArray)
    (k : I.K) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out) :
    OracleComp (Signing.Table.Spec ByteArray BindingDigest) Bool := do
  let d ← liftComp (Signing.sampleSigningKey P256Scalar) (Signing.Table.Spec ByteArray BindingDigest)
  let z ← liftComp (registeredDraw (cfg := cfg) k width signedIndex pre d) (Signing.Table.Spec ByteArray BindingDigest)
  let v := verifier z.2
  innerScore (profile := profile) pg GT HT v valid k schemaWidth (encodeNonce z.2) <$>
    InnerDigestLogical.withDigest (InnerDigestNative.signedProgram d.val (P z.1.1 z.2 (d.val • p256Generator))
      (innerScalarKey pg v) (innerMessage pg v) (parsed z.2).tail)

/-- Opening the inner table changes neither the registered setup nor the
logical-root original acceptance law. -/
theorem registeredLogicalOpen_run (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce ↪ ByteArray)
    (k : I.K) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredLogicalOpen (profile := profile) pg GT HT valid verifier parsed encodeNonce k schemaWidth width signedIndex pre P)
        (fun _ => none) =
      (Signing.sampleSigningKey P256Scalar >>= fun d =>
        registeredDraw (cfg := cfg) k width signedIndex pre d >>= fun z =>
          logicalPreNonceVerify (profile := profile) pg GT HT (verifier z.2) valid (parsed z.2)
            (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)) := by
  unfold registeredLogicalOpen
  simp only [InnerDigestLogical.runCoinsBind]
  apply bind_congr
  intro d
  apply bind_congr
  intro z
  unfold logicalPreNonceVerify
  have he := InnerDigestLogical.withDigest_run (InnerDigestNative.signedProgram d.val (P z.1.1 z.2 (d.val • p256Generator))
    (innerScalarKey pg (verifier z.2)) (innerMessage pg (verifier z.2)) (parsed z.2).tail)
  rw [← he]
  simp only [Signing.Table.run, simulateQ_map, StateT.run_map, Functor.map_map]

/-- Fixing the complete original program's digest table commutes with the
hidden signing key and registered pre-nonce issuance draws. -/
theorem registeredLogicalOpen_fixed (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce ↪ ByteArray)
    (k : I.K) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out) (digests : ByteArray → BindingDigest) :
    simulateQ (Signing.Table.fixed digests)
      (registeredLogicalOpen (profile := profile) pg GT HT valid verifier parsed encodeNonce k schemaWidth width signedIndex pre P) =
        (Signing.sampleSigningKey P256Scalar >>= fun d =>
          registeredDraw (cfg := cfg) k width signedIndex pre d >>= fun z =>
            separatePreNonceNativeVerify (profile := profile) pg (InnerDigestSigning.p256Representative ∘ digests)
              GT HT (verifier z.2) valid (fun Q => InnerDigestNative.forward digests (P z.1.1 z.2 Q))
              d.val k schemaWidth (encodeNonce z.2)) := by
  unfold registeredLogicalOpen
  simp only [simulateQ_bind, InnerDigestLogical.fixedTable_coins, simulateQ_map, scoredFixedRegistered_eq_separate]


private theorem appendDigestCover {A : Type} (P : OracleComp (Signing.Table.Spec ByteArray BindingDigest) A)
    (keys extra : List ByteArray) (h : IsQueryBoundP P (fun t => Signing.Table.outside keys t = true) 0) :
    IsQueryBoundP P (fun t => Signing.Table.outside (keys ++ extra) t = true) 0 := by
  refine IsQueryBoundP.of_imp (fun t ht => ?_) h
  cases t with
  | inl i => exact ht
  | inr msg =>
    simp only [Signing.Table.outside, decide_eq_true_eq, List.mem_append] at ht ⊢
    exact fun h => ht (Or.inl h)

private theorem commonPrefill {A : Type} (P : OracleComp (Signing.Table.Spec ByteArray BindingDigest) A) :
    ∃ keys : List ByteArray, ∀ extra : List ByteArray,
      (Signing.Table.prefill (fun _ => $ᵗ BindingDigest) (keys ++ extra) (fun _ => none) >>= fun c =>
        simulateQ (Signing.Table.fixed (fun m => (c m).getD 0)) P) =ᵈ
        Signing.Table.run (fun _ => $ᵗ BindingDigest) P (fun _ => none) := by
  obtain ⟨keys, hkeys⟩ := Signing.Table.finiteKeys (K := ByteArray) (V := BindingDigest) (O := A) P
  refine ⟨keys, fun extra => ?_⟩
  exact Signing.Table.fixedTable (K := ByteArray) (V := BindingDigest) (O := A)
    (fun _ => $ᵗ BindingDigest) P (keys ++ extra) 0 (appendDigestCover P keys extra hkeys)

variable [DecidableEq G1] [DecidableEq Tom]

/-- The registered shared-inner-digest trial is bounded by the existing
native break and strong-forgery experiments under a common prefilled digest
table. The list returned here covers the whole original program independently
of the secret and issuance. Any additional addresses can be included in the
same presampling. The completion outside the resulting finite list is zero. -/
theorem randomKeySharedDeviceAuthentication_prefilled
    (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n))
    (encodeNonce : Nonce ↪ ByteArray) (hNonce : ∀ n, (verifier n).codec.request.nonce = encodeNonce n)
    (k : I.K) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (hwired : ∀ (digests : ByteArray → BindingDigest) n, let v := verifier n
      (socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates
        (InnerDigestSigning.p256Representative ∘ digests) pg GT HT v.ok v.core v.plugins).Wired)
    (hpositions : ∀ n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out)
    (qMsg qBinding qG qScalar T per : Nat) (hT : 0 < T)
    (hm : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.bridgeCost (limbs := limbs) (reps := cfg.reps) true t = true) qMsg)
    (hB : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .binding t = true) qBinding)
    (hG : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .derivation t = true) qG)
    (hS : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .scalar t = true) qScalar)
    (hp : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .signing t = true) per)
    (fallback : ByteArray) :
    let q := qBinding + qScalar
    let hash := fun digests : ByteArray → BindingDigest => InnerDigestSigning.p256Representative ∘ digests
    let draw := registeredDraw (cfg := cfg) (Nonce := Nonce) k width signedIndex pre
    let source := fun d => draw d >>= fun z =>
      sharedPreNonceVerify (profile := profile) pg GT HT (verifier z.2) valid (parsed z.2)
        (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
    let native := fun digests st n => restoreSeparateDeviceProver (profile := profile) valid
      (fun Q => InnerDigestNative.forward digests (P st n Q))
    let breaks := fun digests => Signing.sampleSigningKey P256Scalar >>= fun d => draw d >>= fun z =>
      preNonceNativeBreak (profile := profile) pg (hash digests) GT HT (verifier z.2)
        (native digests z.1.1 z.2) d.val k (enrolledIssuerLog I k (d.val • p256Generator) z.1.2) q
    let strong := fun digests => Signing.strongForgeExperiment p256XModOrder p256Generator (hash digests)
      (preNonceSigningAdversary (profile := profile) pg (hash digests) GT HT verifier
        k width signedIndex pre (native digests) q T fallback)
    ∃ keys : List ByteArray, ∀ extra : List ByteArray,
      let ensemble := Signing.Table.prefill (fun _ => $ᵗ BindingDigest) (keys ++ extra) (fun _ => none)
      let fix := fun (c : Signing.Table.Cache ByteArray BindingDigest) msg => (c msg).getD 0
      Pr{let b ← Signing.sampleSigningKey P256Scalar >>= source}[b = true] ≤
        Pr{let b ← ensemble >>= fun c => breaks (fix c)}[b = true] +
        (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card (MixedChallenge profile limbs cfg.reps cfg.bc) +
          (T * per : Nat) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
          (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
        Pr{let b ← ensemble >>= fun c => strong (fix c)}[b = true] +
        ((qBinding + 1) * (qBinding + 1 + qG) : ℝ≥0∞) / Fintype.card BindingDigest +
        ((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : ℝ≥0∞) / Fintype.card BindingDigest := by
  intro q hash draw source native breaks strong
  let opened : OracleComp (Signing.Table.Spec ByteArray BindingDigest) Bool :=
    registeredLogicalOpen (profile := profile) pg GT HT valid verifier parsed encodeNonce
    k schemaWidth width signedIndex pre P
  obtain ⟨keys, heap⟩ := commonPrefill opened
  refine ⟨keys, fun extra => ?_⟩
  intro ensemble fix
  let verify := fun digests => Signing.sampleSigningKey P256Scalar >>= fun d => draw d >>= fun z =>
    separatePreNonceNativeVerify (profile := profile) pg (hash digests) GT HT (verifier z.2) valid
      (fun Q => InnerDigestNative.forward digests (P z.1.1 z.2 Q)) d.val k schemaWidth (encodeNonce z.2)
  let innerGap : ℝ≥0∞ := ((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : ℝ≥0∞) / Fintype.card BindingDigest
  let rootGap : ℝ≥0∞ := ((qBinding + 1) * (qBinding + 1 + qG) : ℝ≥0∞) / Fintype.card BindingDigest
  let common : ℝ≥0∞ := ((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) /
      Fintype.card (MixedChallenge profile limbs cfg.reps cfg.bc) +
    (T * per : Nat) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)
  have hFixed : (ensemble >>= fun c => verify (fix c)) =ᵈ
      Signing.Table.run (fun (_ : ByteArray) => $ᵗ BindingDigest) opened (fun _ => none) := by
    have he := heap extra
    have relate : (ensemble >>= fun c => verify (fix c)) =ᵈ
        (ensemble >>= fun c => simulateQ (Signing.Table.fixed (fix c)) opened) := by
      refine EvalDistEq.bind EvalDistEq.rfl (fun c => ?_)
      unfold opened
      rw [registeredLogicalOpen_fixed]
    exact relate.trans he
  have hOuter (d : {s : P256Scalar // s ≠ 0}) (st : State) (n : Nonce) :
      IsQueryBoundP (P st n (d.val • p256Generator))
        (fun t => InnerDigestNative.bridgeCost (limbs := limbs) (reps := cfg.reps) false t = true) qBinding := by
    refine (isQueryBoundP_congr_pred (p' := fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps)
      .binding t = true) ?_).2 (hB d st n)
    rintro ((((i | m) | key) | m) | (scalar | derivation)) <;> rfl
  have hop : Pr{let b ← Signing.sampleSigningKey P256Scalar >>= source}[b = true] ≤
      Pr{let b ← ensemble >>= fun c => verify (fix c)}[b = true] + innerGap := by
    rw [hFixed.prEvent_eq]
    unfold opened
    rw [registeredLogicalOpen_run]
    exact randomKeySharedPreNonceVerify_le_logical (profile := profile) pg GT HT valid verifier parsed
      encodeNonce k schemaWidth width signedIndex pre P qMsg qBinding hm hOuter
  have hSep (digests : ByteArray → BindingDigest) : Pr{let b ← verify digests}[b = true] ≤
      Pr{let b ← breaks digests}[b = true] + (common + rootGap) + Pr{let b ← strong digests}[b = true] := by
    let P' : State → Nonce → SeparateDeviceProver limbs cfg.reps Out := fun st n Q => InnerDigestNative.forward digests (P st n Q)
    have hp' (d : {s : P256Scalar // s ≠ 0}) (st : State) (n : Nonce) (port : InnerDigestNative.Port) (m : Nat)
        (h : IsQueryBoundP (P st n (d.val • p256Generator))
          (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) port t = true) m) :=
      InnerDigestNative.forward_budget digests (P st n (d.val • p256Generator)) port m h
    have hTargetB (d : {s : P256Scalar // s ≠ 0}) (st : State) (n : Nonce) : IsQueryBoundP (P' st n (d.val • p256Generator))
        (fun t => DerivedAuxiliary.baseCost DerivedAuxiliary.rootCost t = true) qBinding := by
      refine (isQueryBoundP_congr_pred (p' := fun t => InnerDigestNative.targetCost (limbs := limbs) (reps := cfg.reps)
        .binding t = true) ?_).2 (hp' d st n .binding qBinding (hB d st n))
      rintro (((i | key) | derivation) | (scalar | msg)) <;> rfl
    have hTargetG (d : {s : P256Scalar // s ≠ 0}) (st : State) (n : Nonce) : IsQueryBoundP (P' st n (d.val • p256Generator))
        (fun t => DerivedAuxiliary.baseCost DerivedAuxiliary.derivationCost t = true) qG := by
      refine (isQueryBoundP_congr_pred (p' := fun t => InnerDigestNative.targetCost (limbs := limbs) (reps := cfg.reps)
        .derivation t = true) ?_).2 (hp' d st n .derivation qG (hG d st n))
      rintro (((i | key) | derivation) | (scalar | msg)) <;> rfl
    have hTargetS (d : {s : P256Scalar // s ≠ 0}) (st : State) (n : Nonce) : IsQueryBoundP (P' st n (d.val • p256Generator))
        (fun t => DerivedAuxiliary.auxCost (fun a => a matches .inl _) t = true) qScalar := by
      refine (isQueryBoundP_congr_pred (p' := fun t => InnerDigestNative.targetCost (limbs := limbs) (reps := cfg.reps)
        .scalar t = true) ?_).2 (hp' d st n .scalar qScalar (hS d st n))
      rintro (((i | key) | derivation) | (scalar | msg)) <;> rfl
    have hTargetSign (d : {s : P256Scalar // s ≠ 0}) (st : State) (n : Nonce) : IsQueryBoundP (P' st n (d.val • p256Generator))
        (fun t => DerivedAuxiliary.auxCost Sum.isRight t = true) per := by
      refine (isQueryBoundP_congr_pred (p' := fun t => InnerDigestNative.targetCost (limbs := limbs) (reps := cfg.reps)
        .signing t = true) ?_).2 (hp' d st n .signing per (hp d st n))
      rintro (((i | key) | derivation) | (scalar | msg)) <;> rfl
    have he := randomKeySeparateDeviceAuthentication (profile := profile) pg (hash digests) GT HT
      valid verifier encodeNonce hNonce k schemaWidth width signedIndex (hwired digests) hpositions pre P'
      qBinding qG qScalar T per hT hTargetB hTargetG hTargetS hTargetSign fallback
    simpa only [verify, breaks, strong, native, draw, registeredDraw, q, common, rootGap,
      add_assoc, add_comm, add_left_comm] using he
  have avg := Socket.prEvent_bind_le_add3 ensemble (fun c => verify (fix c)) (fun c => breaks (fix c))
    (fun c => strong (fix c)) (· = true) (· = true) (· = true) (common + rootGap)
    (fun c _ => hSep (fix c))
  apply hop.trans
  simpa only [common, rootGap, innerGap, add_assoc, add_comm, add_left_comm] using add_le_add avg (le_refl innerGap)

end DeviceBinding.CanonicalFourSlot

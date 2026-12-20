-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestRegistered
import DeviceBinding.InnerDigestNativeReplay

/-! # Registered device authentication with fully lazy shared digest tables -/

namespace DeviceBinding.CanonicalFourSlot

open OracleComp OracleSpec ENNReal Socket

set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom] [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1) (GT HT : Tom)

abbrev DigestWorld := Signing.Table.Spec ByteArray BindingDigest

private noncomputable def replayDraw (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (d : {s : P256Scalar // s ≠ 0}) : ProbComp ((State × List (Fin L → BLSScalar)) × Nonce) :=
  preNonceDraw I k (d.val • p256Generator) signedIndex (signingKeyEnrollment cfg.bx width d).issuedLimbs pre

/-- The registered named-break experiment, with the original issuing key and
issuance log, samples the shared digest lazily throughout extraction. -/
noncomputable def registeredSharedBreakOpen (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out) (q : Nat) : OracleComp DigestWorld Bool := do
  let d ← liftComp (Signing.sampleSigningKey P256Scalar) DigestWorld
  let z ← liftComp (replayDraw (Nonce := Nonce) k width signedIndex pre d) DigestWorld
  nativeBreakOpen (profile := profile) pg GT HT (verifier z.2) valid (P z.1.1 z.2) d.val k
    (enrolledIssuerLog I k (d.val • p256Generator) z.1.2) q

omit [DecidableEq G1] [DecidableEq Tom] in
theorem registeredSharedBreakOpen_fixed (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out) (q : Nat) (digests : ByteArray → BindingDigest) :
    simulateQ (Signing.Table.fixed digests)
      (registeredSharedBreakOpen (profile := profile) pg GT HT valid verifier k width signedIndex pre P q) =
      (Signing.sampleSigningKey P256Scalar >>= fun d => replayDraw (Nonce := Nonce) k width signedIndex pre d >>= fun z =>
        preNonceNativeBreak (profile := profile) pg (InnerDigestSigning.p256Representative ∘ digests) GT HT (verifier z.2)
          (restoreSeparateDeviceProver (profile := profile) valid (fun Q => InnerDigestNative.forward digests (P z.1.1 z.2 Q)))
          d.val k (enrolledIssuerLog I k (d.val • p256Generator) z.1.2) q) := by
  simp only [registeredSharedBreakOpen, simulateQ_bind, InnerDigestLogical.fixedTable_coins, nativeBreakOpen_fixed]
  rfl

omit [DecidableEq G1] [DecidableEq Tom] in
/-- The registered capped strong experiment keeps all original and replay
signatures under one physical signer with an open message-digest table. -/
noncomputable def registeredSharedStrongOpen (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out) (q T : Nat) (fallback : ByteArray) :
    OracleComp DigestWorld Bool := do
  let d ← liftComp (Signing.sampleSigningKey P256Scalar) DigestWorld
  let z ← liftComp (replayDraw (Nonce := Nonce) k width signedIndex pre d) DigestWorld
  nativeStrongOpen (profile := profile) pg GT HT (verifier z.2) valid (P z.1.1 z.2) d.val q T fallback

omit [DecidableEq G1] [DecidableEq Tom] in
theorem registeredSharedStrongOpen_fixed (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out) (q T : Nat) (fallback : ByteArray)
    (digests : ByteArray → BindingDigest) :
    let hash := InnerDigestSigning.p256Representative ∘ digests
    simulateQ (Signing.Table.fixed digests)
      (registeredSharedStrongOpen (profile := profile) pg GT HT valid verifier k width signedIndex pre P q T fallback) =
      Signing.strongForgeExperiment p256XModOrder p256Generator hash
        (preNonceSigningAdversary (profile := profile) pg hash GT HT verifier k width signedIndex pre
          (fun st n => restoreSeparateDeviceProver (profile := profile) valid
            (fun Q => InnerDigestNative.forward digests (P st n Q))) q T fallback) := by
  dsimp only
  rw [Signing.strongForgeExperiment_eq]
  simp only [registeredSharedStrongOpen, simulateQ_bind, InnerDigestLogical.fixedTable_coins, nativeStrongOpen_fixed,
    preNonceSigningAdversary_trial]
  rfl

private theorem digestCover_extend {A : Type} (P : OracleComp DigestWorld A) (small big : List ByteArray)
    (h : IsQueryBoundP P (fun t => Signing.Table.outside small t = true) 0)
    (sub : ∀ msg ∈ small, msg ∈ big) : IsQueryBoundP P (fun t => Signing.Table.outside big t = true) 0 := by
  refine IsQueryBoundP.of_imp (fun t ht => ?_) h
  cases t with
  | inl n => simp [Signing.Table.outside] at ht
  | inr msg =>
    simp only [Signing.Table.outside, decide_eq_true_eq] at ht ⊢
    exact fun hm => ht (sub msg hm)

private def digestTrial (pc : OracleComp DigestWorld Bool) : ProbComp Bool :=
  Signing.Table.run (fun _ => $ᵗ BindingDigest) pc (fun _ => none)

private def jointPrefill (keys : List ByteArray) : ProbComp (Signing.Table.Cache ByteArray BindingDigest) :=
  Signing.Table.prefill (fun _ => $ᵗ BindingDigest) keys (fun _ => none)

private def prefixedTrial (keys : List ByteArray) (pc : OracleComp DigestWorld Bool) : ProbComp Bool :=
  jointPrefill keys >>= fun c => simulateQ (Signing.Table.fixed (fun msg => (c msg).getD 0)) pc

private theorem rewindCoversFrom {A : Type} (original : List ByteArray)
    (initial : Signing.Table.Cache ByteArray BindingDigest) (breaks strong : OracleComp DigestWorld A) :
    ∃ extra : List ByteArray, let prefill := Signing.Table.prefill (fun _ => $ᵗ BindingDigest) (original ++ extra) initial
      let runFixed := fun pc => prefill >>= fun c => simulateQ (Signing.Table.fixed (fun msg => (c msg).getD 0)) pc
      let runLazy := fun pc => Signing.Table.run (fun _ => $ᵗ BindingDigest) pc initial
      runFixed breaks =ᵈ runLazy breaks ∧ runFixed strong =ᵈ runLazy strong := by
  obtain ⟨breakKeys, hBreak⟩ := Signing.Table.finiteKeys (K := ByteArray) (V := BindingDigest) breaks
  obtain ⟨strongKeys, hStrong⟩ := Signing.Table.finiteKeys (K := ByteArray) (V := BindingDigest) strong
  let keys := original ++ (breakKeys ++ strongKeys)
  have coveredBreak : IsQueryBoundP breaks (fun t => Signing.Table.outside keys t = true) 0 := by
    apply digestCover_extend breaks breakKeys keys hBreak
    intro msg mem
    exact List.mem_append_right original (List.mem_append_left strongKeys mem)
  have coveredStrong : IsQueryBoundP strong (fun t => Signing.Table.outside keys t = true) 0 := by
    apply digestCover_extend strong strongKeys keys hStrong
    intro msg mem
    exact List.mem_append_right original (List.mem_append_right breakKeys mem)
  exact ⟨breakKeys ++ strongKeys,
    Signing.Table.fixedTableFrom (K := ByteArray) (V := BindingDigest) (fun _ => $ᵗ BindingDigest) breaks keys 0 initial coveredBreak,
    Signing.Table.fixedTableFrom (K := ByteArray) (V := BindingDigest) (fun _ => $ᵗ BindingDigest) strong keys 0 initial coveredStrong⟩

private theorem rewindCovers (original : List ByteArray) (breaks strong : OracleComp DigestWorld Bool) :
    ∃ extra : List ByteArray,
      prefixedTrial (original ++ extra) breaks =ᵈ digestTrial breaks ∧
      prefixedTrial (original ++ extra) strong =ᵈ digestTrial strong :=
  rewindCoversFrom original (fun _ => none) breaks strong

omit [DecidableEq G1] [DecidableEq Tom] in
/-- An adaptive raw-digest prefix and the actual registered bounded callbacks
can use one common fixed digest table, sampled from any initial cache. Both
marginals retain the prefix result. Scalar and derivation roles retain their
existing P7 interpretation in the actual callback programs. -/
theorem registeredSharedCallbacks_fromCache {Seen : Type} (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out) (q T : Nat) (fallback : ByteArray)
    (priorKeys : List ByteArray) (initial : Signing.Table.Cache ByteArray BindingDigest)
    (publicQueries : OracleComp DigestWorld Seen) :
    let breaks := registeredSharedBreakOpen (profile := profile) pg GT HT valid verifier k width signedIndex pre P q
    let strong := registeredSharedStrongOpen (profile := profile) pg GT HT valid verifier k width signedIndex pre P q T fallback
    let withPrefix := fun pc : OracleComp DigestWorld Bool => do
      let seen ← publicQueries
      let won ← pc
      pure (seen, won)
    ∃ extra : List ByteArray, let prefill := Signing.Table.prefill (fun _ => $ᵗ BindingDigest) (priorKeys ++ extra) initial
      let runFixed := fun pc => prefill >>= fun c => simulateQ (Signing.Table.fixed (fun msg => (c msg).getD 0)) (withPrefix pc)
      let runLazy := fun pc => Signing.Table.run (fun _ => $ᵗ BindingDigest) (withPrefix pc) initial
      runFixed breaks =ᵈ runLazy breaks ∧ runFixed strong =ᵈ runLazy strong := by
  intro breaks strong withPrefix
  exact rewindCoversFrom priorKeys initial (withPrefix breaks) (withPrefix strong)

/-- The registered device-authentication inequality holds with a genuinely
lazy digest table in the original, in the complete named-break experiment,
and in the actual bounded strong-forgery experiment. All digest requests in
each experiment use its one table. This includes requests only reached after
replay, rejected alternatives, and the final recovery and verification reads. -/
theorem randomKeySharedDeviceAuthentication_lazy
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
    let source := fun d => replayDraw (cfg := cfg) (Nonce := Nonce) k width signedIndex pre d >>= fun z =>
      sharedPreNonceVerify (profile := profile) pg GT HT (verifier z.2) valid (parsed z.2)
        (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
    let breaks := registeredSharedBreakOpen (profile := profile) pg GT HT valid verifier k width signedIndex pre P q
    let strong := registeredSharedStrongOpen (profile := profile) pg GT HT valid verifier k width signedIndex pre P q T fallback
    let lazyTrial := fun pc : OracleComp DigestWorld Bool => Signing.Table.run (fun _ => $ᵗ BindingDigest) pc (fun _ => none)
    Pr{let b ← Signing.sampleSigningKey P256Scalar >>= source}[b = true] ≤
      Pr{let b ← lazyTrial breaks}[b = true] +
      (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card (MixedChallenge profile limbs cfg.reps cfg.bc) +
        (T * per : Nat) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
        (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
      Pr{let b ← lazyTrial strong}[b = true] +
      ((qBinding + 1) * (qBinding + 1 + qG) : ℝ≥0∞) / Fintype.card BindingDigest +
      ((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : ℝ≥0∞) / Fintype.card BindingDigest := by
  intro q source breaks strong lazyTrial
  obtain ⟨original, hOriginal⟩ := randomKeySharedDeviceAuthentication_prefilled (profile := profile) pg GT HT valid
    verifier parsed encodeNonce hNonce k schemaWidth width signedIndex hwired hpositions pre P
    qMsg qBinding qG qScalar T per hT hm hB hG hS hp fallback
  obtain ⟨extra, breakLaw, strongLaw⟩ := rewindCovers original breaks strong
  change _ ≤ Pr{let b ← digestTrial breaks}[b = true] + _ + Pr{let b ← digestTrial strong}[b = true] + _ + _
  rw [← breakLaw.prEvent_eq, ← strongLaw.prEvent_eq]
  unfold prefixedTrial jointPrefill breaks strong
  simp only [registeredSharedBreakOpen_fixed, registeredSharedStrongOpen_fixed]
  exact hOriginal extra

end DeviceBinding.CanonicalFourSlot

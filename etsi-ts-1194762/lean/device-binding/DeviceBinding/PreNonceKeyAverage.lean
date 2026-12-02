-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalEnrollment
import DeviceBinding.CanonicalKeyAverage
import DeviceBinding.PreNonceAuthentication

namespace DeviceBinding.CanonicalFourSlot

open OracleComp OracleSpec ENNReal Rewinding Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private theorem signingPrelude_run {A B : Type} (messageHash : ByteArray → P256Scalar)
    (secret : P256Scalar) (draw : ProbComp A)
    (next : A → OracleComp (Signing.SigningSpec P256Scalar ByteArray) B) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator messageHash secret)
      (liftComp draw (Signing.SigningSpec P256Scalar ByteArray) >>= next)).run [] =
    draw >>= fun z => (simulateQ (Signing.signingImpl p256XModOrder p256Generator messageHash secret)
      (next z)).run [] := by
  let base := Signing.signingImpl p256XModOrder p256Generator messageHash secret
  let sign : QueryImpl (ByteArray →ₒ Option (Signing.Signature P256Scalar))
      (StateT (Signing.Log P256Scalar ByteArray) ProbComp) := fun msg => base (.inr msg)
  have he : base = coins (S := Signing.Log P256Scalar ByteArray) + sign := by
    funext q
    cases q <;> rfl
  change (simulateQ base (liftComp draw (Signing.SigningSpec P256Scalar ByteArray) >>= next)).run [] = _
  rw [simulateQ_bind, StateT.run_bind]
  have hdraw : (simulateQ base (liftComp draw (Signing.SigningSpec P256Scalar ByteArray))).run [] =
      (fun z => (z, [])) <$> draw := by
    rw [he]
    change (simulateQ (coins (S := Signing.Log P256Scalar ByteArray) + sign)
      (liftComp draw (unifSpec + (ByteArray →ₒ Option (Signing.Signature P256Scalar))))).run [] = _
    rw [QueryImpl.simulateQ_add_liftComp_left, coins_run_any]
  rw [hdraw, bind_map_left]

private theorem signingPrelude_budget {A : Type} (draw : ProbComp A) :
    IsQueryBoundP (liftComp draw (Signing.SigningSpec P256Scalar ByteArray))
      (fun query => query.isRight = true) 0 := by
  induction draw using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
      rw [liftComp_bind]
      change IsQueryBoundP
        (liftM (OracleSpec.query (spec := Signing.SigningSpec P256Scalar ByteArray) (.inl n)) >>= fun coin =>
          liftComp (next coin) (Signing.SigningSpec P256Scalar ByteArray)) (fun q => q.isRight = true) 0
      rw [isQueryBoundP_query_bind_iff]
      simpa using ih

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (messageHash : ByteArray → P256Scalar) (GT HT : Tom)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc

/-- On the supplied public key, perform the actual BBS pre-issuance under the
independent issuer key, draw the request nonce, then run the native capped
signing adversary for the retained state and nonce. -/
noncomputable def preNonceSigningAdversary
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → PreNonceProver profile limbs cfg.reps cfg.bc Out)
    (q T : ℕ) (fallback : ByteArray) (Q : P256Point) :
    OracleComp (Signing.SigningSpec P256Scalar ByteArray) (ByteArray × Signing.Signature P256Scalar) :=
  if hQ : Q ≠ 0 then do
    let en := canonicalDeviceEnrollment cfg.bx width Q hQ
    let z ← liftComp (preNonceDraw I k Q signedIndex en.issuedLimbs pre)
      (Signing.SigningSpec P256Scalar ByteArray)
    let v := verifier z.2
    authenticationSigningAdversary (profile := profile) v.device v.scalar messageHash pg GT HT
      v.ok v.core v.plugins
      (fun key => Signing.decorateSignedMixed (keys v.codec v.scalar v.device) (P z.1.1 z.2 key))
      (q + 4) T fallback Q
  else pure (fallback, (0, 0))

/-- The pre-issuance setup consumes no ECDSA calls. The actual all-phase adversary
charges at most one base pass and T complete replay passes. -/
theorem preNonceSigningAdversary_budget
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → PreNonceProver profile limbs cfg.reps cfg.bc Out)
    (q T per : ℕ) (fallback : ByteArray) (Q : P256Point)
    (hp : ∀ st n, IsQueryBoundP (P st n Q) (fun t => t.isRight = true) per) :
    IsQueryBoundP (preNonceSigningAdversary (profile := profile) pg messageHash GT HT verifier
      k width signedIndex pre P q T fallback Q) (fun t => t.isRight = true) ((T + 1) * per) := by
  unfold preNonceSigningAdversary
  split
  · rw [← Nat.zero_add ((T + 1) * per)]
    refine isQueryBoundP_bind (signingPrelude_budget _) (fun z _ => ?_)
    apply authenticationSigningAdversary_budget
    exact Signing.decorateSignedMixed_signingBound _ _ _ (hp z.1.1 z.2)
  · simp

/-- The ordinary strong game with the all-phase adversary has exactly the
existing pre-nonce strong trial after conditioning on its sampled secret. -/
theorem preNonceSigningAdversary_trial
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → PreNonceProver profile limbs cfg.reps cfg.bc Out)
    (q T : ℕ) (fallback : ByteArray) (d : {s : P256Scalar // s ≠ 0}) :
    Signing.strongForgeTrial p256XModOrder p256Generator messageHash
      (preNonceSigningAdversary (profile := profile) pg messageHash GT HT verifier
        k width signedIndex pre P q T fallback) d.val =
    (preNonceDraw I k (d.val • p256Generator) signedIndex (signingKeyEnrollment cfg.bx width d).issuedLimbs pre >>=
      fun z => preNonceNativeStrong (profile := profile) pg messageHash GT HT
        (verifier z.2) (P z.1.1 z.2) d.val q T fallback) := by
  have hn : d.val • p256Generator ≠ 0 := smul_ne_zero d.property p256Generator_ne_zero
  simp only [Signing.strongForgeTrial, preNonceSigningAdversary, dite_eq_left hn]
  rw [signingPrelude_run, map_bind]
  rfl

variable [DecidableEq G1] [DecidableEq Tom]

/-- Registered native device authentication over one uniform nonzero enrollment
secret, the actual successful-issuance log, and the fresh public nonce. The
ECDSA term is the ordinary random-key strong game of the public-key-only
all-phase adversary. -/
theorem randomKeyPreNonceNativeAuthentication
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (encodeNonce : Nonce ↪ ByteArray) (hNonce : ∀ n, (verifier n).codec.request.nonce = encodeNonce n)
    (k : I.K) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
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
    (P : State → Nonce → PreNonceProver profile limbs cfg.reps cfg.bc Out)
    (q T per : ℕ) (hT : 0 < T)
    (hq : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => Signing.isSignedNativeMixedQuery t = true) q)
    (hp : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => t.isRight = true) per)
    (fallback : ByteArray) :
    let draw := fun d : {s : P256Scalar // s ≠ 0} =>
      (preNonceDraw I k (d.val • p256Generator) signedIndex
        (signingKeyEnrollment cfg.bx width d).issuedLimbs pre : ProbComp ((State × List (Fin L → BLSScalar)) × Nonce))
    let verify := fun d => draw d >>= fun z =>
      preNonceNativeVerify (profile := profile) pg messageHash GT HT
        (verifier z.2) (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
    let breaks := fun d => draw d >>= fun z =>
      preNonceNativeBreak (profile := profile) pg messageHash GT HT (verifier z.2) (P z.1.1 z.2) d.val k
        (enrolledIssuerLog I k (d.val • p256Generator) z.1.2) q
    let adv := preNonceSigningAdversary (profile := profile) pg messageHash GT HT verifier
      k width signedIndex pre P q T fallback
    Pr{let b ← Signing.sampleSigningKey P256Scalar >>= verify}[b = true] ≤
      Pr{let b ← Signing.sampleSigningKey P256Scalar >>= breaks}[b = true] +
      (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (T * per : ℕ) * (2 / ((p256Order - 9 : ℕ) : ℝ≥0∞)) + (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
      Pr{let b ← Signing.strongForgeExperiment p256XModOrder p256Generator messageHash adv}[b = true] := by
  intro draw verify breaks adv
  rw [Signing.strongForgeExperiment_eq]
  refine prEvent_bind_le_add3 (Signing.sampleSigningKey P256Scalar) verify breaks
    (fun d => Signing.strongForgeTrial p256XModOrder p256Generator messageHash adv d.val)
    (· = true) (· = true) (· = true) _ ?_
  intro d _
  simp only [adv, preNonceSigningAdversary_trial]
  exact preNonceNativeAuthentication (profile := profile) pg messageHash GT HT verifier encodeNonce hNonce
    k schemaWidth d.val d.property (signingKeyEnrollment cfg.bx width d) signedIndex hwired hpositions
    pre P q T per hT (hq d) (hp d) fallback

end DeviceBinding.CanonicalFourSlot

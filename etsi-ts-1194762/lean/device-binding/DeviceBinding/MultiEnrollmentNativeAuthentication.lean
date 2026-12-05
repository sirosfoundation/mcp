-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentNativeTrial
import DeviceBinding.MultiEnrollmentPreNonce
import DeviceBinding.NativeQueryRates

/-! # The native multiple-enrollment game after actual BBS issuance

The BBS issuer logs every successful forwarded issuance from the enrollment
prelude before the public presentation nonce is sampled. The same prelude and
nonce law is used by the original verifier, the retained-pair break, and the
P-256 adversary. The prelude uses its own BBS issuer, so the subsequent
original execution and replays share one ECDSA signer with an initially
empty chronological history.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec ENNReal Rewinding Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private theorem liftIssuance_run {A B : Type} (messageHash : ByteArray → P256Scalar)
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

private theorem liftIssuance_budget {A : Type} (draw : ProbComp A) :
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

variable {Id G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
variable (encodeNonce : Nonce ↪ ByteArray)
variable (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs) (target : Id) (k : I.K)
variable (pre : MultiEnrollmentPreNonce.Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
variable (P : State → Nonce → PreNonceProver profile limbs cfg.reps cfg.bc Out)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Draw" => (State × List (RegisteredPresentationIssuance registry)) × Nonce
local notation "draw" => (MultiEnrollmentPreNonce.preNonceDraw registry I k pre : ProbComp Draw)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The typed prelude forwards at most the caller's BBS signing budget to the
ordinary issuer, independently of its later P-256 signing budget. -/
theorem multiEnrollmentPreNonceNativeIssuer_budget (b : Nat)
    (hpre : IsQueryBoundP (pre (I.pk k) registry.publicKey) (fun t => t.isRight = true) b) :
    IsQueryBoundP (MultiEnrollmentPreNonce.route registry (I.dom (I.pk k))
      (pre (I.pk k) registry.publicKey) []) (fun t => t.isRight = true) b :=
  MultiEnrollmentPreNonce.route_signBudget registry (I.dom (I.pk k)) _ [] b hpre

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- For the actual prelude, absence at the configured issuer domain is exactly
absence of the full vector in the issuer oracle's successful-signature log. -/
theorem multiEnrollmentPreNonceNative_unissued_iff (z : Draw) (hz : z ∈ support draw)
    (m : Fin L → BLSScalar) :
    (¬ ∃ r ∈ z.1.2.map RegisteredPresentationIssuance.record,
      r.domain = I.dom (I.pk k) ∧ r.messages = m) ↔ m ∉ MultiEnrollmentPreNonce.messagesLog registry z.1.2 := by
  have hlog := MultiEnrollmentPreNonce.preNonceDraw_supported registry I k pre z hz
  constructor
  · intro hn hm
    obtain ⟨entry, hentry, hmessages⟩ := (MultiEnrollmentPreNonce.mem_messagesLog registry z.1.2 m).mp hm
    exact hn ⟨entry.record, List.mem_map.mpr ⟨entry, hentry, rfl⟩, (hlog entry hentry).1, hmessages⟩
  · intro hn ⟨r, hr, _, hmessages⟩
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hr
    exact hn ((MultiEnrollmentPreNonce.mem_messagesLog registry z.1.2 m).mpr ⟨entry, hentry, hmessages⟩)

/-- The named external-signing adversary samples the real multi-issuance prelude
and public nonce, then runs the capped native forger against one P-256 signer. -/
noncomputable def multiEnrollmentPreNonceNativeSigningAdversary (schemaWidth q T : Nat) (fallback : ByteArray) :
    P256Point → OracleComp (Signing.SigningSpec P256Scalar ByteArray) (ByteArray × Signing.Signature P256Scalar) :=
  fun Q => do
    let z ← liftComp draw (Signing.SigningSpec P256Scalar ByteArray)
    multiEnrollmentNativeSigningAdversary pg messageHash GT HT (verifier z.2) registry target (P z.1.1 z.2)
      k schemaWidth (encodeNonce z.2) q T fallback Q

/-- BBS pre-issuance contributes zero P-256 calls. The cap charges one original
pass and at most T replays, with at most `per` forwarded calls per pass. -/
theorem multiEnrollmentPreNonceNativeSigningAdversary_budget (schemaWidth q T per : Nat)
    (fallback : ByteArray) (Q : P256Point)
    (hp : ∀ st n, IsQueryBoundP (P st n Q) (fun t => t.isRight = true) per) :
    IsQueryBoundP (multiEnrollmentPreNonceNativeSigningAdversary pg messageHash GT HT verifier encodeNonce
      registry target k pre P schemaWidth q T fallback Q) (fun t => t.isRight = true) ((T + 1) * per) := by
  unfold multiEnrollmentPreNonceNativeSigningAdversary
  rw [← Nat.zero_add ((T + 1) * per)]
  refine isQueryBoundP_bind (liftIssuance_budget draw) ?_
  intro z _
  apply multiEnrollmentNativeSigningAdversary_budget
  exact hp z.1.1 z.2

/-- Under the actual signer, the all-phase adversary uses the same law for its
honest prelude and the original-then-replay signing experiment. -/
theorem multiEnrollmentPreNonceNativeSigningAdversary_trial (secret : P256Scalar)
    (schemaWidth q T : Nat) (fallback : ByteArray) :
    Signing.strongForgeTrial p256XModOrder p256Generator messageHash
      (multiEnrollmentPreNonceNativeSigningAdversary pg messageHash GT HT verifier encodeNonce
        registry target k pre P schemaWidth q T fallback) secret =
    (draw >>= fun z => multiEnrollmentNativeStrong pg messageHash GT HT (verifier z.2) registry target
      (P z.1.1 z.2) secret k schemaWidth (encodeNonce z.2) q T fallback) := by
  simp only [Signing.strongForgeTrial, multiEnrollmentPreNonceNativeSigningAdversary]
  rw [liftIssuance_run, map_bind]
  rfl

variable [DecidableEq G1] [DecidableEq Tom]

/-- End-to-end native authentication for a fixed challenge device. The native
verifier and the extraction break run with the actual BBS pre-issuance law.
The ordinary strong-forgery experiment for the fixed ECDSA key runs the named
public-key adversary above. The theorem applies to each challenge profile. -/
theorem multiEnrollmentPreNonceNativeAuthentication (secret : P256Scalar) (hnonzero : secret ≠ 0)
    (hkey : registry.publicKey target = secret • p256Generator) (hsep : registry.Separates target)
    (schemaWidth : Nat)
    (hwired : ∀ n, let v := verifier n
      (socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT
        v.ok v.core v.plugins).Wired)
    (hindexes : ∀ n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      PresentationEnrollmentIndexes (codec := v.codec) v.scalar pg v.core registry o)
    (q T per : Nat) (hT : 0 < T)
    (hq : ∀ st n, IsQueryBoundP (P st n (secret • p256Generator))
      (fun t => Signing.isSignedNativeMixedQuery t = true) q)
    (hp : ∀ st n, IsQueryBoundP (P st n (secret • p256Generator)) (fun t => t.isRight = true) per)
    (fallback : ByteArray) :
    let verify := fun z : Draw => multiEnrollmentNativeVerify pg messageHash GT HT (verifier z.2) registry target
      (P z.1.1 z.2) secret k schemaWidth (encodeNonce z.2)
    let breaks := fun z : Draw => multiEnrollmentNativeBreak pg messageHash GT HT (verifier z.2) registry target
      (P z.1.1 z.2) secret k schemaWidth (encodeNonce z.2) z.1.2 q
    let adv := multiEnrollmentPreNonceNativeSigningAdversary pg messageHash GT HT verifier encodeNonce
      registry target k pre P schemaWidth q T fallback
    Pr{let b ← draw >>= verify}[b = true] ≤
      Pr{let b ← draw >>= breaks}[b = true] +
      (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (T * per : Nat) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
      Pr{let b ← Signing.strongForgeTrial p256XModOrder p256Generator messageHash adv secret}[b = true] := by
  dsimp only
  rw [multiEnrollmentPreNonceNativeSigningAdversary_trial]
  refine prEvent_bind_le_add3 draw _ _ _ (· = true) (· = true) (· = true) _ ?_
  intro z _
  exact multiEnrollmentNativeAuthenticationTrial pg messageHash GT HT (verifier z.2) registry target (P z.1.1 z.2)
    secret hnonzero hkey hsep k schemaWidth (encodeNonce z.2) z.1.2 (hwired z.2) (hindexes z.2)
    q T per hT (hq z.1.1 z.2) (hp z.1.1 z.2) fallback

/-- For both native profiles and the three recommended configurations, the
first-accepting extraction loss stays below the indicated power of two at a
native challenge budget of 2⁶⁴. -/
theorem multiEnrollmentNativeExtractionRates (q : Nat) (hq : q ≤ 2 ^ 64) :
    ∀ p : Profile, NativeLossBelow p 8 1 128 q 60 ∧ NativeLossBelow p 6 1 128 q 61 ∧
      NativeLossBelow p 4 2 112 q 63 :=
  fun p => nativeLossAtMost64 p q hq

end DeviceBinding.CanonicalFourSlot

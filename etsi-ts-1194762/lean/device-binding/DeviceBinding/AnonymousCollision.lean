-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousReplayPass
import DeviceBinding.AnonymousEnrollmentReplay
import DeviceBinding.SigningLateReplay
import DeviceBinding.P256Usable

/-! # Replay nonce collisions across all anonymous enrollment keys -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (baseCost resolve_embed embed)

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest : Nat}

def AnyReplayPoint (keys : Fin honest → EnrollmentSecret) (hash : ByteArray → P256Scalar)
    (target : Signing.LateTarget P256Point ByteArray) (logs : Logs honest) : Prop :=
  ∃ who, Signing.PointSeen p256Generator (honestPublicKey (keys who)).val hash target (logs who)

/-- Evaluate both public ports at fixed tables while retaining the genuine private coins. -/
def fixedPublic {A : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp MixedPublicReads A) : ProbComp A :=
  simulateQ (Signing.Table.fixed sha) (fixedMixedShake shake P)

theorem fixedPublic_bind {A B : Type} (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp MixedPublicReads A)
    (next : A → OracleComp MixedPublicReads B) :
    fixedPublic sha shake (P >>= next) =
      (fixedPublic sha shake P >>= fun a => fixedPublic sha shake (next a)) := by
  simp only [fixedPublic, fixedMixedShake, simulateQ_bind]

/-- A frozen physical signing request at fixed public tables uses the randomized
signer for its requested key and updates only that key’s log. -/
theorem fixedPublic_sign (keys : Fin honest → EnrollmentSecret)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (who : Fin honest) (msg : ByteArray) (logs : Logs honest) :
    fixedPublic sha shake ((walletStep keys (.inl (.inr (who,msg)))).run logs) =
      (fun z => (z.1, Function.update logs who z.2)) <$>
        ((Signing.signingImpl p256XModOrder p256Generator
          (InnerDigestSigning.p256Representative ∘ sha) (keys who).val (.inr msg)).run (logs who)) := by
  have fixed := Signing.DigestReplay.fixedImpl p256XModOrder p256Generator
    InnerDigestSigning.p256Representative (keys who).val sha
    ((Signing.SigningSpec P256Scalar ByteArray).query (.inr msg)) (logs who)
  simp only [simulateQ_spec_query] at fixed
  simp only [walletStep, StateT.run, fixedPublic, fixedMixedShake, simulateQ_bind, resolve_embed,
    simulateQ_pure, map_eq_bind_pure_comp]
  simp only [StateT.run] at fixed
  rw [fixed]
  rfl

private theorem fixedPublic_lift_clean {A : Type} (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp MixedPublicReads A)
    (logs : Logs honest) (bad : Logs honest → Prop) (clean : ¬ bad logs) :
    Pr{let z ← fixedPublic sha shake ((StateT.lift P : StateT (Logs honest) _ A).run logs)}[bad z.2] = 0 := by
  simp [StateT.run_lift, fixedPublic, fixedMixedShake, simulateQ_map, prEvent_norm, clean]

private theorem fixedPublic_step_loss (keys : Fin honest → EnrollmentSecret)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (target : Signing.LateTarget P256Point ByteArray) (logs : Logs honest)
    (clean : ¬ AnyReplayPoint keys (InnerDigestSigning.p256Representative ∘ sha) target logs)
    (q : (WalletClient honest).Domain) :
    Pr{let z ← fixedPublic sha shake ((walletStep keys q).run logs)}[
      AnyReplayPoint keys (InnerDigestSigning.p256Representative ∘ sha) target z.2] ≤
      if baseCost Sum.isRight q = true then 2 / ((p256Order - 9 : Nat) : ℝ≥0∞) else 0 := by
  rcases q with (n | ⟨who,msg⟩) | ((k | ⟨dst,bytes⟩) | k)
  · exact (fixedPublic_lift_clean sha shake (MixedPublicReads.query (.inl (.inl n))) logs _ clean).le
  case inr.inl.inl =>
    exact (fixedPublic_lift_clean sha shake (MixedPublicReads.query (.inl (.inr k))) logs _ clean).le
  case inr.inl.inr =>
    exact (fixedPublic_lift_clean sha shake (embed (bbsScalarView <$> nativeExpand bytes dst)) logs _ clean).le
  case inr.inr =>
    exact (fixedPublic_lift_clean sha shake (MixedPublicReads.query (.inr k)) logs _ clean).le
  rw [fixedPublic_sign]
  let hash := InnerDigestSigning.p256Representative ∘ sha
  let step := (Signing.signingImpl p256XModOrder p256Generator hash (keys who).val (.inr msg)).run (logs who)
  let bad := fun z : Option (Signing.Signature P256Scalar) × SigningLog =>
    AnyReplayPoint keys hash target (Function.update logs who z.2)
  let seen := fun z : Option (Signing.Signature P256Scalar) × SigningLog =>
    Signing.PointSeen p256Generator (honestPublicKey (keys who)).val hash target z.2
  simp only [prEvent_norm]
  change Pr{let z ← step}[bad z] ≤ 2 / ((p256Order - 9 : Nat) : ℝ≥0∞)
  have mono : Pr{let z ← step}[bad z] ≤ Pr{let z ← step}[seen z] := by
    refine prEvent_mono_of_support step bad seen fun z _ hit => ?_
    obtain ⟨i, atPoint⟩ := hit
    by_cases same : i = who
    · subst i
      simpa [seen] using atPoint
    · exact (clean ⟨i, by simpa [Function.update_of_ne same] using atPoint⟩).elim
  have hstep := Signing.signingStep_point_loss p256XModOrder p256Generator hash (keys who).val
    p256Generator_ne_zero target (logs who) (fun seen' => clean ⟨who, seen'⟩) (.inr msg)
  simp only [Sum.isRight_inr, ite_true] at hstep
  apply mono.trans
  apply hstep.trans
  gcongr
  exact_mod_cast p256_usableNonces_lower _ _ (keys who).property

/-- Uniform in the original message and K, both public tables and every honest key.
The query predicate counts a forwarded signing request under any key. -/
theorem runWallet_fixed_collision (keys : Fin honest → EnrollmentSecret)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (target : Signing.LateTarget P256Point ByteArray) {A : Type}
    (calls : OracleComp (WalletClient honest) A) (s : Nat) (logs : Logs honest)
    (budget : IsQueryBoundP calls (fun q => baseCost Sum.isRight q = true) s)
    (clean : ¬ AnyReplayPoint keys (InnerDigestSigning.p256Representative ∘ sha) target logs) :
    Pr{let z ← fixedPublic sha shake (runWallet keys calls logs)}[
      AnyReplayPoint keys (InnerDigestSigning.p256Representative ∘ sha) target z.2] ≤
      s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  let b : ℝ≥0∞ := 2 / ((p256Order - 9 : Nat) : ℝ≥0∞)
  induction calls using OracleComp.inductionOn generalizing s logs with
  | pure a =>
    simp [runWallet, fixedPublic, fixedMixedShake, clean]
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    simp only [runWallet, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, fixedPublic_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun z => AnyReplayPoint keys (InnerDigestSigning.p256Representative ∘ sha) target z.2) _
      (ε := ((if baseCost Sum.isRight q = true then s - 1 else s : Nat) : ℝ≥0∞) * b)
      fun z _ good => ih z.1 _ z.2 (budget.2 z.1) good).trans ?_
    refine (add_le_add (fixedPublic_step_loss keys sha shake target logs clean q) le_rfl).trans ?_
    by_cases h : baseCost Sum.isRight q = true
    · have positive := budget.1.resolve_left (not_not.mpr h)
      simp only [h, ite_true]
      change b + ((s - 1 : Nat) : ℝ≥0∞) * b ≤ s * b
      rw [← one_add_mul, ← Nat.cast_one, ← Nat.cast_add, show 1 + (s - 1) = s by omega]
    · simp [h, b]

end DeviceBinding.AnonymousEnrollment

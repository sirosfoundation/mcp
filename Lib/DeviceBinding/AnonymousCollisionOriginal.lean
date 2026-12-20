-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousCollision

/-! # Charging the replay suffix of a retained original

The prefix may use both public ports, including during registration and issuance.
Its private state supplies the accepted original and enrolled secrets to the
experiment. No recovered owner is an input to the replay schedule.
-/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork
open Signing.ReplayAuxiliary (baseCost)

set_option maxRecDepth 8192

variable {honest controlled L width limbs : Nat} {PK Nonce G1 St A : Type}
variable {schema : Schema L width limbs}

/-- An event bounded uniformly on fixed SHA and SHAKE tables has the same bound on the
two lazy public ports, also when the initial SHA cache has populated cells. -/
theorem runMixedPublic_le_of_fixedPublic (P : OracleComp MixedPublicReads A)
    (initial : Cache) (bad : A → Prop) (b : ℝ≥0∞)
    (each : ∀ sha shake, Pr{let z ← fixedPublic sha shake P}[bad z] ≤ b) :
    Pr{let z ← runMixedPublic P initial}[bad z] ≤ b := by
  obtain ⟨ft,shakeLaw⟩ := mixedPublic_lazyShakeLaw P initial
  rw [← (shakeLaw ft (fun _ h => h)).prEvent_eq bad]
  refine prEvent_bind_le_of_forall_le _ _ _ fun ext => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun words => ?_
  let shake := joinedShake (exteriorShakeTable ft ext) words
  let rawProgram := fixedMixedShake shake P
  obtain ⟨footprint,covers⟩ := Signing.Table.finiteKeys rawProgram
  have shaLaw := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest)
    rawProgram footprint 0 initial covers
  change Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) rawProgram initial}[bad z] ≤ b
  rw [← shaLaw.prEvent_eq bad]
  exact prEvent_bind_le_of_forall_le _ _ _ fun c => each (fun k => (c k).getD 0) shake

/-- After an arbitrary prefix, run all additional physical wallet calls from an
empty suffix. The original, physical replies and every per-key suffix are jointly
retained. A prefix can abort registration by returning none. -/
noncomputable def replaySuffixAfter (prepare : OracleComp MixedPublicReads (Option St))
    (keys : St → Fin honest → EnrollmentSecret) (calls : St → OracleComp (WalletClient honest) A) :
    OracleComp MixedPublicReads (Option (St × (A × Logs honest))) := do
  match ← prepare with
  | none => pure none
  | some st => (fun z => some (st,z)) <$> runWallet (keys st) (calls st) (fun _ => [])

/-- Appending the physical suffixes to the original snapshot produces exactly the
same open program as continuing the frozen signer directly from that snapshot.
The replay reply, per-key full logs and retained original stay joint. -/
theorem replaySuffixAfter_fromSnapshot (prepare : OracleComp MixedPublicReads (Option St))
    (keys : St → Fin honest → EnrollmentSecret) (calls : St → OracleComp (WalletClient honest) A)
    (snapshot : St → Logs honest) :
    (Option.map (fun z => (z.1, z.2.1, (LogViews.mk (snapshot z.1) z.2.2).full))) <$>
      replaySuffixAfter prepare keys calls = (do
        match ← prepare with
        | none => pure none
        | some st => (fun z => some (st,z)) <$> runWallet (keys st) (calls st) (snapshot st)) := by
  simp only [replaySuffixAfter, map_bind]
  apply bind_congr
  rintro (_ | st)
  · rfl
  · simp only [Functor.map_map]
    rw [runWallet_fromSnapshot (keys st) (calls st) (snapshot st), Functor.map_map]
    rfl

def RetainedReplayPoint
    (original : St → Original schema PK Nonce G1 honest controlled)
    (out : Option (St × (A × Logs honest))) : Prop :=
  match out with
  | none => False
  | some (st, _, suffix) => ∃ accepted who, (original st).accepted = some accepted ∧
      ReplayPointSeen (original st) suffix who accepted

/-- Charge the actual replay-only collision event even if the owner is selected
after replay. The prefix must retain the registered public points and the digest
read on the accepted message. Its acceptance and private state may depend on all
previous public reads. The cap counts only subsequently forwarded requests. -/
theorem replaySuffixAfter_collision
    (prepare : OracleComp MixedPublicReads (Option St))
    (keys : St → Fin honest → EnrollmentSecret) (calls : St → OracleComp (WalletClient honest) A)
    (original : St → Original schema PK Nonce G1 honest controlled) (s : Nat) (initial : Cache)
    (budget : ∀ st, IsQueryBoundP (calls st) (fun q => baseCost Sum.isRight q = true) s)
    (consistent : ∀ sha shake st, some st ∈ support (fixedPublic sha shake prepare) →
      ∀ acc, (original st).accepted = some acc →
        acc.digest = sha acc.view.target.message ∧
        ∀ who, (original st).registry.publicKey (.inl who) = honestPublicKey (keys st who)) :
    Pr{let out ← runMixedPublic (replaySuffixAfter prepare keys calls) initial}[
      RetainedReplayPoint original out] ≤ s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  apply runMixedPublic_le_of_fixedPublic
  intro sha shake
  simp only [replaySuffixAfter, fixedPublic, fixedMixedShake, simulateQ_bind]
  apply prEvent_bind_le_of_forall_le_of_support
  intro state reachable
  cases state with
  | none => simp [RetainedReplayPoint]
  | some st =>
    simp only [simulateQ_map, prEvent_norm]
    cases hacc : (original st).accepted with
    | none => simp [RetainedReplayPoint, hacc]
    | some acc =>
      obtain ⟨digest,registered⟩ := consistent sha shake st reachable acc hacc
      have empty : ¬ AnyReplayPoint (keys st) (InnerDigestSigning.p256Representative ∘ sha)
          acc.view.target (fun _ => []) := by simp [AnyReplayPoint, Signing.PointSeen]
      have bound := runWallet_fixed_collision (keys st) sha shake acc.view.target
        (calls st) s (fun _ => []) (budget st) empty
      apply le_trans _ bound
      apply prEvent_mono_of_support
      intro z _ hit
      obtain ⟨accepted,who,observed,seen⟩ := hit
      rw [hacc, Option.some.injEq] at observed
      subst accepted
      refine ⟨who, ?_⟩
      simpa only [ReplayPointSeen, registered, digest, Signing.PointSeen, Signing.PointMatches,
        Function.comp_apply] using seen

end DeviceBinding.AnonymousEnrollment

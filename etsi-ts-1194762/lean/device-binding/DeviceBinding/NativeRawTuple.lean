-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedRawChallenge
import DeviceBinding.SigningMixedLive

/-! # Reconstructing raw tuple replies through the typed native oracle

The compiler forwards scalar and signing queries. At the device port it obtains
one typed native answer and combines it with an independent uniform discarded
coordinate, cached by the same logical key.
-/

namespace DeviceBinding.Signing

open OracleComp OracleSpec Star Socket

set_option exponentiation.threshold 1024

variable {ScalarKey H Root Ix Word F Msg Device Pad Out A : Type}

abbrev RawTupleWithSigner (ScalarKey H Root Ix Word F Msg : Type) :=
  TupleSpec H Root Ix Word + ((ScalarKey →ₒ Nat) + (Msg →ₒ Option (Signature F)))

def isRawTuplePublic {H ScalarKey Msg : Type} : (ℕ ⊕ H) ⊕ (ScalarKey ⊕ Msg) → Bool
  | .inl (.inr _) | .inr (.inl _) => true
  | _ => false

def isRawTupleSigning {H ScalarKey Msg : Type} : (ℕ ⊕ H) ⊕ (ScalarKey ⊕ Msg) → Bool
  | .inr (.inr _) => true
  | _ => false

abbrev PaddingCache (H Pad : Type) := H → Option Pad

private def nativeTupleLiftCoins (P : ProbComp A) :
    OracleComp (NativeMixedWithSigner ScalarKey H Device F Msg) A :=
  simulateQ (fun n => (NativeMixedWithSigner ScalarKey H Device F Msg).query (.inl (.inl (.inl n)))) P

private theorem nativeTupleLiftCoins_zero (P : ProbComp A)
    (count : (NativeMixedWithSigner ScalarKey H Device F Msg).Domain → Prop) [DecidablePred count]
    (h : ∀ n, ¬ count (.inl (.inl (.inl n)))) :
    IsQueryBoundP (nativeTupleLiftCoins (F := F) (Device := Device) P) count 0 := by
  refine IsQueryBoundP.simulateQ_of_step (isQueryBoundP_false P 0) (fun _ hf => hf.elim) (fun n _ => ?_)
  exact (isQueryBoundP_query_iff _ _ 0).2 (fun hc => (h n hc).elim)

/-- The extra coordinate is drawn once per logical key. Repeated raw requests use
both the same cached padding and the same typed native oracle cell. -/
noncomputable def restoreRawTupleImpl [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad) :
    QueryImpl (RawTupleWithSigner ScalarKey H Root Ix Word F Msg)
      (StateT (PaddingCache H Pad) (OracleComp (NativeMixedWithSigner ScalarKey H Device F Msg)))
  | .inl (.inl n) => StateT.lift ((NativeMixedWithSigner ScalarKey H Device F Msg).query (.inl (.inl (.inl n))))
  | .inl (.inr key) => fun cached => do
      let answer ← (NativeMixedWithSigner ScalarKey H Device F Msg).query (.inl (.inr key))
      match cached key with
      | some pad => pure (e.symm (answer, pad), cached)
      | none =>
        let pad ← nativeTupleLiftCoins ($ᵗ Pad)
        pure (e.symm (answer, pad), Function.update cached key (some pad))
  | .inr (.inl key) => StateT.lift ((NativeMixedWithSigner ScalarKey H Device F Msg).query (.inl (.inl (.inr key))))
  | .inr (.inr msg) => StateT.lift ((NativeMixedWithSigner ScalarKey H Device F Msg).query (.inr msg))

/-- Compile a raw-tuple adversary to the ordinary live typed native interface. -/
noncomputable def restoreRawTuple [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out) :
    OracleComp (NativeMixedWithSigner ScalarKey H Device F Msg) Out :=
  (simulateQ (restoreRawTupleImpl e) P).run' (fun _ => none)

private def restoredAddress (t : (ℕ ⊕ H) ⊕ (ScalarKey ⊕ Msg)) : ((ℕ ⊕ ScalarKey) ⊕ H) ⊕ Msg :=
  match t with
  | .inl (.inl n) => .inl (.inl (.inl n))
  | .inl (.inr k) => .inl (.inr k)
  | .inr (.inl k) => .inl (.inl (.inr k))
  | .inr (.inr m) => .inr m

private theorem restoreRawTuple_bound [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (count : (NativeMixedWithSigner ScalarKey H Device F Msg).Domain → Prop) [DecidablePred count]
    (hcoin : ∀ n, ¬ count (.inl (.inl (.inl n)))) (q : ℕ)
    (h : IsQueryBoundP P (fun t => count (restoredAddress t)) q) :
    IsQueryBoundP (restoreRawTuple e P) count q := by
  rw [restoreRawTuple, StateT.run'_eq, isQueryBoundP_map_iff]
  apply IsQueryBoundP.simulateQ_run_StateT_of_step h
  intro t cache
  have hQuery (t' : (NativeMixedWithSigner ScalarKey H Device F Msg).Domain) :
      IsQueryBoundP ((NativeMixedWithSigner ScalarKey H Device F Msg).query t' :
        OracleComp (NativeMixedWithSigner ScalarKey H Device F Msg) _) count (if count t' then 1 else 0) :=
    (isQueryBoundP_query_iff _ _ _).mpr (fun ht => by simp [ht])
  rcases t with (n | key) | (key | msg)
  · simp only [restoreRawTupleImpl, restoredAddress, StateT.run_lift]
    exact isQueryBoundP_bind (m := 0) (hQuery _) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [restoreRawTupleImpl, restoredAddress]
    change IsQueryBoundP (_ >>= _) _ _
    refine isQueryBoundP_bind (m := 0) (hQuery _) (fun _ _ => ?_)
    cases hc : cache key with
    | some pad => simp
    | none =>
      exact isQueryBoundP_bind (m := 0) (nativeTupleLiftCoins_zero _ _ hcoin)
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [restoreRawTupleImpl, restoredAddress, StateT.run_lift]
    exact isQueryBoundP_bind (m := 0) (hQuery _) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [restoreRawTupleImpl, restoredAddress, StateT.run_lift]
    exact isQueryBoundP_bind (m := 0) (hQuery _) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- No additional public queries are spent reconstructing discarded coordinates. -/
theorem restoreRawTuple_publicBudget [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (q : ℕ) (h : IsQueryBoundP P (fun t => isRawTuplePublic t = true) q) :
    IsQueryBoundP (restoreRawTuple e P) (fun t => isSignedNativeMixedQuery t = true) q := by
  apply restoreRawTuple_bound e P _ (fun n h => by cases h) q
  refine (isQueryBoundP_congr_pred (fun t => ?_)).mpr h
  rcases t with (n | k) | (k | m) <;> rfl

/-- No additional signing calls are spent reconstructing discarded coordinates. -/
theorem restoreRawTuple_signingBudget [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (per : ℕ) (h : IsQueryBoundP P (fun t => isRawTupleSigning t = true) per) :
    IsQueryBoundP (restoreRawTuple e P) (fun t => t.isRight = true) per := by
  apply restoreRawTuple_bound e P _ (fun n h => by cases h) per
  refine (isQueryBoundP_congr_pred (fun t => ?_)).mpr h
  rcases t with (n | k) | (k | m) <;> rfl

/-- Separate the raw root and retained typed coordinates from the discarded bits. -/
def rawDeviceTupleEquiv (p : Profile) (limbs reps bits : ℕ) (h : bits ≤ 384) :
    RawDeviceAnswer limbs reps ≃ DeviceAnswer p limbs reps bits × DiscardedDeviceBits p limbs reps bits :=
  (Equiv.prodCongr (Equiv.refl BindingDigest) (deviceDerivationEquiv p limbs reps bits h)).trans
    (Equiv.prodAssoc BindingDigest (ChallengeWords p limbs reps bits) (DiscardedDeviceBits p limbs reps bits)).symm

@[simp] theorem rawDeviceTupleEquiv_fst (p : Profile) (limbs reps bits : ℕ) (h : bits ≤ 384)
    (a : RawDeviceAnswer limbs reps) :
    (rawDeviceTupleEquiv p limbs reps bits h a).1 = projectDeviceTuple p limbs reps bits h a := rfl

end DeviceBinding.Signing

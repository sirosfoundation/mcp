-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSingleDeviceWireVerifier
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon
set_option autoImplicit false
variable {A : Type}

/-- Check a finite fixture's complete public read transcript. Missing
SHA or SHAKE addresses cause rejection. -/
def fixtureReads (sha : ByteArray → Option BindingDigest) (shake : ByteArray → Option Prefix128)
    (P : OracleComp VerifierReads A) : Option A :=
  simulateQ (show QueryImpl VerifierReads Option from fun q => match q with | .inl k => sha k | .inr k => shake k) P

/-- The same result is obtained under every total table extending the supplied rows. -/
theorem fixtureReads_agree (sha : ByteArray → Option BindingDigest) (shake : ByteArray → Option Prefix128)
    (table : ByteArray → BindingDigest) (bits : ByteArray → Prefix128)
    (shaHit : ∀ k v, sha k = some v → table k = v)
    (shakeHit : ∀ k v, shake k = some v → bits k = v)
    (P : OracleComp VerifierReads A) (a : A) (hit : fixtureReads sha shake P = some a) :
    evalVerifierReads table bits P = a := by
  induction P using OracleComp.inductionOn with
  | pure v => exact Option.some.inj hit
  | query_bind q cont ih =>
    simp only [fixtureReads, evalVerifierReads, simulateQ_bind, simulateQ_spec_query] at hit ⊢
    rcases q with k | k
    · change (sha k).bind _ = _ at hit
      cases h : sha k with
      | none => rw [h] at hit; cases hit
      | some v =>
        rw [h] at hit
        change evalVerifierReads _ _ (cont (table k)) = _
        rw [shaHit k v h]
        exact ih v hit
    · change (shake k).bind _ = _ at hit
      cases h : shake k with
      | none => rw [h] at hit; cases hit
      | some v =>
        rw [h] at hit
        change evalVerifierReads _ _ (cont (bits k)) = _
        rw [shakeHit k v h]
        exact ih v hit

theorem fixtureReads_sound (sha : ByteArray → Option BindingDigest) (shake : ByteArray → Option Prefix128)
    (P : OracleComp VerifierReads A) (a : A) (hit : fixtureReads sha shake P = some a) :
    evalVerifierReads (fun k => (sha k).getD 0) (fun k => (shake k).getD 0) P = a :=
  fixtureReads_agree sha shake _ _ (fun k v h => by rw [h]; rfl)
    (fun k v h => by rw [h]; rfl) P a hit

end DeviceBinding.AnonymousEnrollment.Search

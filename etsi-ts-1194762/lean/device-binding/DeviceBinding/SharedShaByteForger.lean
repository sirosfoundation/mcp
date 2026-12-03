-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaSigningRead
import DeviceBinding.SharedShaReplayPositional

/-! # The named byte-message ECDSA experiment with explicit digest errors

The candidate retains its original message and its final virtual SHA read.
The physical challenger verifies the original bytes with its immutable hash.
Signing-request mismatches and final-candidate mismatches are separate events.
-/
namespace DeviceBinding.SharedShaReplay.SigningRead
open OracleComp OracleSpec ENNReal SharedShaXmd
set_option exponentiation.threshold 1024
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

abbrev CheckedCandidate := TargetCandidate × BindingDigest

def checkCandidate (P : OracleComp PublicPhysical TargetCandidate) : OracleComp PublicPhysical CheckedCandidate := do
  let c ← P
  let d ← PublicPhysical.query (.inr c.1)
  pure (c,d)

private def recovered (fallback : ByteArray) (z : Option CheckedCandidate × Cache) : TargetCandidate :=
  (z.1.map Prod.fst).getD (fallback,(0,0))

/-- This adversary knows the public key only. It submits original byte
messages to the real signer and returns the message and signature obtained
from the specified replay. A rejected simulation produces a losing fallback. -/
noncomputable def byteForger (targets : TargetKey → Word48)
    (prover : P256Point → OracleComp PublicPhysical TargetCandidate)
    (fallback : ByteArray) (initial : Cache) (Q : P256Point) : OracleComp Physical TargetCandidate :=
  recovered fallback <$> simulateQ (resolveTargets targets)
    (targetPhysicalClient readAuthenticationB0 (simulateQ preRead (checkCandidate (prover Q))) initial)

def candidateConflict : TargetOutcome CheckedCandidate → (ByteArray → BindingDigest) → Prop
  | ((none,_),_), _ => False
  | ((some ((msg,sig),d),_),_), physical => sig.1 ≠ 0 ∧ d ≠ physical msg

def virtualCandidateWin (Q : P256Point) : TargetOutcome CheckedCandidate → Prop
  | ((none,_),_) => False
  | ((some ((msg,sig),d),_),log) =>
    Signing.StrongWin p256XModOrder p256Generator Q (fun _ => InnerDigestSigning.p256Representative d) log msg sig

private def physicalCandidateWin (Q : P256Point) (physical : ByteArray → BindingDigest) :
    TargetOutcome CheckedCandidate → Prop
  | ((none,_),_) => False
  | ((some ((msg,sig),_),_),log) =>
    Signing.StrongWin p256XModOrder p256Generator Q (InnerDigestSigning.p256Representative ∘ physical) log msg sig

private theorem win_or_conflict (Q : P256Point) (physical : ByteArray → BindingDigest) (z : TargetOutcome CheckedCandidate) :
    virtualCandidateWin Q z → physicalCandidateWin Q physical z ∨ candidateConflict z physical := by
  rcases z with ⟨⟨(_ | ⟨⟨msg,sig⟩,d⟩),c⟩,log⟩
  · intro h; exact h.elim
  · intro h
    by_cases same : d = physical msg
    · left
      simpa only [virtualCandidateWin, physicalCandidateWin, Signing.StrongWin, SignatureValid,
        same, Function.comp_apply] using h
    · exact Or.inr ⟨h.1.1,same⟩

private theorem challenger_score (targets : TargetKey → Word48) (physical : ByteArray → BindingDigest)
    (secret : P256Scalar) (prover : P256Point → OracleComp PublicPhysical TargetCandidate)
    (fallback : ByteArray) (initial : Cache) :
    let Q := secret • p256Generator
    let real := immutableTargetRun readAuthenticationB0 targets physical secret
      (simulateQ preRead (checkCandidate (prover Q))) initial []
    Pr{let z ← real}[physicalCandidateWin Q physical z] =
      Pr{let b ← (Signing.strongForgeTrial p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ physical)
        (byteForger targets prover fallback initial) secret)}[b = true] := by
  classical
  intro Q real
  simp only [Signing.strongForgeTrial, byteForger, simulateQ_map, StateT.run_map, Functor.map_map]
  change Pr{let z ← real}[physicalCandidateWin Q physical z] = Pr{let z ← real}[_]
  apply congrArg (fun event : TargetOutcome CheckedCandidate → Prop => Pr{let z ← real}[event z])
  funext z
  rcases z with ⟨⟨(_ | ⟨⟨msg,sig⟩,d⟩),c⟩,log⟩ <;>
    simp [recovered,physicalCandidateWin,Signing.StrongWin,SignatureValid,Q]
  exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm

/-- Unconditional transfer from a fixed-target virtual win to the named
strong-unforgeability experiment on bytes, up to discrepancies at the
queried signing messages and the final candidate. The bound assigns these
two events their actual probabilities for the supplied client. -/
theorem virtualWin_le_byteForge (targets : TargetKey → Word48) (physical : ByteArray → BindingDigest)
    (secret : P256Scalar) (prover : P256Point → OracleComp PublicPhysical TargetCandidate)
    (fallback : ByteArray) (initial : Cache) :
    let Q := secret • p256Generator
    let checked := checkCandidate (prover Q)
    let virtual := virtualTargetRun readAuthenticationB0 targets secret checked initial []
    Pr{let z ← virtual}[virtualCandidateWin Q z] ≤
      Pr{let b ← (Signing.strongForgeTrial p256XModOrder p256Generator
        (InnerDigestSigning.p256Representative ∘ physical) (byteForger targets prover fallback initial) secret)}[b = true] +
      mismatch readAuthenticationB0 targets physical secret checked initial [] +
      Pr{let z ← virtual}[candidateConflict z physical] := by
  intro Q checked virtual
  have hop := (comparison readAuthenticationB0 targets physical secret checked initial [] (physicalCandidateWin Q physical)).1
  rw [← challenger_score targets physical secret prover fallback initial]
  exact (prEvent_mono virtual _ _ (win_or_conflict Q physical)).trans
    ((prEvent_or_le virtual _ _).trans (add_le_add hop le_rfl))

theorem preRead_signBudget {A : Type} (P : OracleComp PublicPhysical A) (q : Nat)
    (h : IsQueryBoundP P (fun t => publicPhysicalSignCost t = true) q) :
    IsQueryBoundP (simulateQ preRead P) (fun t => publicPhysicalSignCost t = true) q := by
  refine h.simulateQ_of_step ?_ ?_
  · rintro ((n | msg) | key) ht <;> cases ht
    unfold preRead
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [publicPhysicalSignCost]), fun _ => ?_⟩
    exact (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos
  · rintro ((n | msg) | key) ht
    · exact (isQueryBoundP_query_iff _ _ 0).2 (fun hc => by cases hc)
    · exact (ht rfl).elim
    · exact (isQueryBoundP_query_iff _ _ 0).2 (fun hc => by cases hc)

theorem byteForger_signBudget (targets : TargetKey → Word48) (prover : P256Point → OracleComp PublicPhysical TargetCandidate)
    (fallback : ByteArray) (initial : Cache) (Q : P256Point) (q : Nat)
    (h : IsQueryBoundP (prover Q) (fun t => publicPhysicalSignCost t = true) q) :
    IsQueryBoundP (byteForger targets prover fallback initial Q) (fun t => t.isRight = true) q := by
  rw [byteForger, isQueryBoundP_map_iff]
  apply resolveTargets_signBudget
  apply targetPhysicalClient_signBudget
  apply preRead_signBudget
  unfold checkCandidate
  refine isQueryBoundP_bind (n := q) (m := 0) h (fun c _ => ?_)
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [publicPhysicalSignCost]),fun _ => isQueryBoundP_pure _ _ _⟩

end DeviceBinding.SharedShaReplay.SigningRead

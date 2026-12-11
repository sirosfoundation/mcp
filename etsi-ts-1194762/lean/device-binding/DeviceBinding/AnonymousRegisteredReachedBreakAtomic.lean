-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredPickedBreakBudget

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (schema : Schema L base.transfer.bx limbs) (encode : Nonce → AnnexVerifierNonce)
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- The selected SHA collision retains the exact evidence and picked observations. -/
def ReachedSelectedCollisionAt (table : ByteArray → BindingDigest)
    (out : Option E × Logs honest) : Prop :=
  ∃ (e : E) (z : PickedRows Row p limbs S T U V) (a b bbs : Obs),
    out.1 = some e ∧ PickedObservations base I schema p valid S T U V check e z a b bbs ∧
      selectedCollision base.pedersen v (scheduledRound p) table parsed (pickedViews base p a b z)

/-- The BBS B0 collision retains the same evidence and picked observations. -/
def ReachedB0CollisionAt (table : ByteArray → BindingDigest)
    (out : Option E × Logs honest) : Prop :=
  ∃ (e : E) (z : PickedRows Row p limbs S T U V) (a b bbs : Obs),
    out.1 = some e ∧ PickedObservations base I schema p valid S T U V check e z a b bbs ∧
      collideAt table (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v a)

/-- A reached picked break splits into six atomic same-output events. -/
theorem reachedPickedBreakAt_cases_flat (ext table : ByteArray → BindingDigest)
    (GT HT : TomPoint) (out : Option E × Logs honest)
    (broken : ReachedPickedBreakAt base I v parsed schema encode p valid S T U V check
      ext table GT HT out) :
    (∃ k, UnexplainedForge base I v schema encode p valid S T U V check k out) ∨
    (∃ k, UnexplainedKey base I v schema p valid S T U V check k out) ∨
    UnexplainedGenRel base I v schema p valid S T U V check out ∨
    ReachedOpeningBreakAt base I v schema encode p valid S T U V check ext GT HT out ∨
    ReachedSelectedCollisionAt base I v parsed schema p valid S T U V check table out ∨
    ReachedB0CollisionAt base I v schema p valid S T U V check table out := by
  have cases := reachedPickedBreakAt_cases base I v parsed schema encode p valid S T U V
    check ext table GT HT out broken
  rcases cases with issuerCase | openingCase | hashCase
  · rcases issuerCase with forge | key | gen
    · exact Or.inl forge
    · exact Or.inr (Or.inl key)
    · exact Or.inr (Or.inr (Or.inl gen))
  · exact Or.inr (Or.inr (Or.inr (Or.inl openingCase)))
  · obtain ⟨e,z,a,b,bbs,some_e,obs,collision⟩ := hashCase
    rcases collision with selected | b0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨e,z,a,b,bbs,some_e,obs,selected⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨e,z,a,b,bbs,some_e,obs,b0⟩))))

end DeviceBinding.AnonymousEnrollment.Search

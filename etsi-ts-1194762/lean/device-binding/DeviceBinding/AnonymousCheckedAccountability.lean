-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalForgery
import DeviceBinding.AnonymousMatchedAlternatives

/-! # Accountability on checked views of the same original presentation

The key used to test original-message freshness may come from any explanation
of the witness actually returned. Renewals for the same vector cannot change
its signing history. The forgery output uses only the physical sibling.
-/
namespace DeviceBinding.AnonymousEnrollment
open Socket CanonicalFourSlot SharedShaReplay SharedShaReplay.AuxiliaryCommon
open SharedShaReplay.ShakeFork
variable {honest controlled L limbs coreCount : Nat} {G1 Tom Out PK Nonce : Type}
variable {cfg : TransferConfig} {profile : Profile} {schema : Schema L cfg.bx limbs}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps
local notation "Views" => SelectedViews Obs limbs (PARoles profile)

theorem checkedAccountability_cases (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (k : I.K) (orig : Original schema PK Nonce G1 honest controlled) (accepted : RetainedAcceptance G1 L limbs)
    (s : Views) (b : (v.scalar 0).Proof) (suffix : Logs honest)
    (src : MatchedOriginal pg v orig accepted s.original)
    (key : v.core.pk ((v.scalar 0).statement s.original.output) = I.pk k) (pair : BbsPairAt pg v s.original b)
    (checks : MatchedSiblingChecks pg v outside GT HT valid s)
    (digest : outside (innerMessage pg v s.original.output) = s.original.inner)
    (bad : AccountabilityFailure pg orig
      ((matchedRecovery (profile := profile) pg v valid orig s.original s.physical (some b)).map Prod.snd)) :
    (physicalForgery (profile := profile) pg v valid (fun i => orig.registry.publicKey (.inl i))
      accepted s.original s.physical (LogViews.mk orig.originalLogs suffix).full).isSome ∨
    (∃ i, ReplayPointSeen orig suffix i accepted) ∨
    (∃ ops m A e, bbsExtract pg v s.original b = .sig ops m A e ∧
        UnissuedCoreForgery v.core.sg (I.sk k) orig accepted m A e) ∨
    IssuerKeyExposure pg v k s.original b ∨ GeneratorRelationAt pg v s.original b ∨
    MatchedOpeningRelation pg v orig outside GT HT valid s b := by
  rcases matchedRecovery_or_break pg v outside GT HT valid k orig accepted s b src key pair checks digest with
    ⟨row,w,returned,explains⟩ | broken
  · rw [returned] at bad
    rcases bad with miss | ⟨w',projected,accepted',entry,who,other,owner,fresh⟩
    · exact (miss.2 ⟨w,rfl,accepted,row,explains⟩).elim
    · have eqW : w = w' := Option.some.inj projected
      subst w'
      have eqA : accepted = accepted' := Option.some.inj (explains.retained.symm.trans other.retained)
      subst accepted'
      have sameOwner := (row.owner_eq_of_messages_eq entry (explains.fullVector.trans other.fullVector.symm)).trans owner
      rcases explains.fullFresh_or_replayPoint pg sameOwner fresh suffix with full | hit
      · exact Or.inl (physicalForgery_of_matched pg v valid orig accepted s.original s.physical (some b)
          suffix row w who sameOwner returned explains full)
      · exact Or.inr (Or.inl ⟨who,hit⟩)
  · exact Or.inr (Or.inr broken)

end DeviceBinding.AnonymousEnrollment

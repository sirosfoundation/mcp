-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousBbsSignedSearch

/-! # Check the returned BBS proof at the retained original statement

An auxiliary BBS sibling needs only its local verifier check. Equality of
the BBS seed either binds the two statements and first messages, or gives
two different physical SHA inputs with the same digest. This argument
applies to any indexed-signer output family.
-/
namespace DeviceBinding.AnonymousEnrollment.Search
open Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.AuxiliaryTrials

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

noncomputable def localBbsOK (o : Obs) : Bool :=
  let slot := v.scalar 0
  slot.fs.checks (slot.statement o.output) (slot.proof o.output) &&
    decide (slot.fs.chal (slot.statement o.output) (slot.proof o.output) = o.scalars 0)

def bbsB0Address (o : Obs) : ByteArray := b0Key (bbsPayload pg v o.output) bbsTag

theorem scored_localBbsOK (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (o : Obs) (log : SigningLog)
    (ok : registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (o,log) = true) :
    localBbsOK pg v o = true := by
  simpa only [localBbsOK, Bool.and_eq_true, decide_eq_true_eq] using
    registeredScore_bbs (profile := profile) pg v GT HT valid k schemaWidth nonce (o,log) ok

omit [AddCommGroup Tom] [Module TomScalar Tom]

theorem localBbsPair_or_collision (outside : ByteArray → BindingDigest) (a b : Obs)
    (checkedA : localBbsOK pg v a = true) (checkedB : localBbsOK pg v b = true)
    (seed : outside (bbsB0Address pg v b) = outside (bbsB0Address pg v a))
    (different : b.scalars 0 ≠ a.scalars 0) :
    BbsPairAt pg v a ((v.scalar 0).proof b.output) ∨
      (bbsB0Address pg v b ≠ bbsB0Address pg v a ∧
        outside (bbsB0Address pg v b) = outside (bbsB0Address pg v a)) := by
  by_cases same : bbsPayload pg v b.output = bbsPayload pg v a.output
  · left
    rw [bbsPayload_eq, bbsPayload_eq] at same
    obtain ⟨stmt,first⟩ := (v.scalar 0).payload_inj _ _ _ _ same
    simp only [localBbsOK,Bool.and_eq_true,decide_eq_true_eq] at checkedA checkedB
    rw [stmt] at first checkedB
    exact ⟨checkedA.1, checkedB.1, first.symm, by rw [checkedA.2, checkedB.2]; exact Ne.symm different⟩
  · exact Or.inr ⟨fun eq => same (b0Key_injective bbsTag eq), seed⟩

theorem observedBbsScalar (outside : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (s : SeedTable) (out : Out) :
    let obs := fixedObservation (profile := profile) pg v (joinFirst outside bbsTag s) shake parsed out
    let seed := outside (bbsB0Address pg v obs)
    obs.scalars 0 = bbsProject outside seed (s seed) := by
  have addr : registeredScalarAddress pg v 0 out = (bbsTag, bbsPayload pg v out) := rfl
  simp only [bbsB0Address, fixedObservation, addr, joined_expand, bbsProject]

/-- Selection returns the actual second BBS proof on a passing row. No
successful issuance or honest-key signing history is assumed by this check. -/
theorem firstBbsProof_or_collision (outside : ByteArray → BindingDigest) (F : SeedTable → Obs)
    (s : SeedTable) {V : Nat} (draws : Fin V → BindingDigest) (word : BindingDigest)
    (scalar : ∀ t, let seed := outside (bbsB0Address pg v (F t))
      (F t).scalars 0 = bbsProject outside seed (t seed))
    (accepted : localBbsOK pg v (F s) = true)
    (found : firstPassing (partnerTest F (localBbsOK pg v) (outside ∘ bbsB0Address pg v)
        (bbsProject outside) s) draws = some word) :
    let d := outside (bbsB0Address pg v (F s))
    let b := F (Function.update s d word)
    BbsPairAt pg v (F s) ((v.scalar 0).proof b.output) ∨
        (bbsB0Address pg v b ≠ bbsB0Address pg v (F s) ∧ outside (bbsB0Address pg v b) = d) := by
  intro d b
  have success := firstPassing_sound _ _ _ found
  simp only [partnerTest,Bool.and_eq_true,decide_eq_true_eq,Function.comp_apply] at success
  obtain ⟨⟨⟨_,checked⟩,same⟩,changed⟩ := success
  apply localBbsPair_or_collision pg v outside (F s) b accepted checked same
  have atB := scalar (Function.update s d word)
  change b.scalars 0 = bbsProject outside (outside (bbsB0Address pg v b))
    (Function.update s d word (outside (bbsB0Address pg v b))) at atB
  change outside (bbsB0Address pg v b) = d at same
  rw [same,Function.update_self] at atB
  rw [atB, scalar s]
  exact changed

end DeviceBinding.AnonymousEnrollment.Search

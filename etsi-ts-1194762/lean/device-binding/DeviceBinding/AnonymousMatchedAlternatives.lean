-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousMatchedRecovery

/-! # Named alternatives for matched anonymous recovery

These conditions concern the records selected by the BBS and device searches.
Their probability belongs to the replay analysis. Once the siblings satisfy
the checks, the postprocessor returns an explanation or one of the checked
issuer and generator witnesses below.
-/

namespace DeviceBinding.AnonymousEnrollment
open Socket CanonicalFourSlot SharedShaReplay SharedShaReplay.AuxiliaryCommon
open SharedShaReplay.ShakeFork

variable {honest controlled L limbs coreCount : Nat} {G1 Tom Out PK Nonce : Type}
variable {cfg : TransferConfig} {profile : Profile} {schema : Schema L cfg.bx limbs}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps
local notation "Views" => SelectedViews Obs limbs (PARoles profile)

/-- Verification, same-statement and challenge differences for the particular
physical and auxiliary observations. None depends on an enrollment. -/
def MatchedSiblingChecks (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (s : Views) : Prop :=
  let check := commonDeviceChecks (profile := profile) pg v outside GT HT valid
  let good := fun o : Obs => sharesAnchor pg v s.original.output o.output ∧ check o
  let word := fun o : Obs => (observationAnswer profile valid o).2
  check s.original ∧ good s.physical ∧ (∀ j, good (s.transfer j)) ∧ (∀ role, good (s.field role)) ∧
    (∀ j, ∃ t, (word s.original).transfer j t ≠ (word (s.transfer j)).transfer j t) ∧
    fieldChallenge (word s.original).link ≠ fieldChallenge (word (s.field none)).link ∧
    ∃ i, (word s.original).smBit i ≠ (word s.physical).smBit i ∧
      (paChallenge (word s.original) i ≠ paChallenge (word s.physical) i ∨
       paChallenge (word s.original) i ≠ paChallenge (word (s.field (paChoice profile i))) i)

private theorem selected_of_sibling_checks (outside : ByteArray → BindingDigest) (GT HT : Tom)
    (valid : cfg.Valid) (s : Views) (checks : MatchedSiblingChecks pg v outside GT HT valid s)
    (Q : P256Point) (ops : DeviceOpenings) (enrolled : enrolledOpenings pg v s.original Q ops) :
    selectedRecovery pg v outside GT HT valid s Q ops := by
  obtain ⟨orig, ⟨anchor, physical⟩, trans, field, diff, link, i, bit, point⟩ := checks
  obtain ⟨enrollment, opened, values⟩ := enrolled
  exact ⟨i, diff, aligned_observations_recover (profile := profile) pg v outside GT HT valid s.original
    s.physical (s.field none) (s.field (paChoice profile i)) s.transfer i Q ops orig anchor physical
    trans (field none).1 (field none).2 (field _).1 (field _).2 diff link bit point enrollment opened values⟩

variable [DecidableEq G1] [DecidableEq Tom]

/-- Each generator alternative uses the deterministic relation scans at the
row and ordered core openings actually returned by the searches. -/
def MatchedOpeningRelation (orig : Original schema PK Nonce G1 honest controlled)
    (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (s : Views) (b : (v.scalar 0).Proof) : Prop :=
  ∃ ops m A e row, bbsExtract pg v s.original b = .sig ops m A e ∧
    firstIssuedRow orig.issued (v.core.domain ((v.scalar 0).statement s.original.output)) m = some row ∧
    let coeffs := selectedOpeningRelations pg v outside GT HT valid s row.record.publicKey
      (selectedCoreOpenings pg v (.sig ops m A e))
    IsGenRel [GT,HT] coeffs.1 ∨ IsGenRel [pg.Y0,pg.Y1] coeffs.2

/-- With checked, aligned siblings for this retained original, missing
recoveries can be attributed to concrete issuer or commitment breaks. -/
theorem matchedRecovery_or_break (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (k : I.K) (orig : Original schema PK Nonce G1 honest controlled) (accepted : RetainedAcceptance G1 L limbs)
    (s : Views) (b : (v.scalar 0).Proof) (src : MatchedOriginal pg v orig accepted s.original)
    (key : v.core.pk ((v.scalar 0).statement s.original.output) = I.pk k) (pair : BbsPairAt pg v s.original b)
    (checks : MatchedSiblingChecks pg v outside GT HT valid s)
    (digest : outside (innerMessage pg v s.original.output) = s.original.inner) :
    (∃ row witness, matchedRecovery (profile := profile) pg v valid orig s.original s.physical (some b) =
        some (row,witness) ∧ Explains pg orig accepted witness row) ∨
    (∃ ops m A e, bbsExtract pg v s.original b = .sig ops m A e ∧
        UnissuedCoreForgery v.core.sg (I.sk k) orig accepted m A e) ∨
      IssuerKeyExposure pg v k s.original b ∨ GeneratorRelationAt pg v s.original b ∨
        MatchedOpeningRelation pg v orig outside GT HT valid s b := by
  have sound := v.core.sound k _ _ b key pair
  change coreHolds _ _ _ _ _ _ _ _ (bbsExtract pg v s.original b) at sound
  cases h : bbsExtract pg v s.original b with
  | key e =>
    rw [h] at sound
    exact Or.inr (Or.inr (Or.inl ⟨e, h, (eq_neg_of_add_eq_zero_left sound).symm⟩))
  | genRel m =>
    rw [h] at sound
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, h, isGenRel_bm _ _ _ _ sound⟩)))
  | sig ops m A e =>
    rw [h] at sound
    let domain := v.core.domain ((v.scalar 0).statement s.original.output)
    cases found : firstIssuedRow orig.issued domain m with
    | none =>
      have hd : accepted.view.domain = domain := (congrArg AcceptedView.domain src.view).trans src.domain.symm
      refine Or.inr (Or.inl ⟨ops, m, A, e, rfl, src.retained, congrArg AcceptedView.domain src.view, ?_, ?_⟩)
      · rw [hd]
        exact sound.2.2.2
      · rintro ⟨row, mem, dom, vector⟩
        exact List.find?_eq_none.mp found row mem (decide_eq_true ⟨dom.trans hd, vector⟩)
    | some row =>
      obtain ⟨_, _, vector⟩ := firstIssuedRow_some found
      let enrollment := orig.registry.enrollment schema row.owner
      have agrees := issuanceAgrees_of_ev3 (codec := v.codec) v.scalar pg v.core enrollment s.original.output
        row.record schema.deviceIndex src.indexCount src.positions row.publicKey_matches row.limbs_signed
      let coreOps := selectedCoreOpenings pg v (.sig ops m A e)
      have enrolled : enrolledOpenings pg v s.original row.record.publicKey coreOps := by
        rw [row.publicKey_matches]
        exact enrolledOpenings_of_issuanceAgrees pg v s.original k _ enrollment ops m A e row.record
          vector agrees sound src.decoded
      have result := selected_of_sibling_checks pg v outside GT HT valid s checks row.record.publicKey coreOps enrolled
      rcases selectedRecovery_candidate_or_relations pg v outside GT HT valid s row.record.publicKey coreOps
          digest result with ⟨sig, scan, _⟩ | relation
      · left
        let w : Recovery L limbs := ⟨m, orderedCoreOpenings pg v ops, sig⟩
        have returned : matchedRecovery (profile := profile) pg v valid orig s.original s.physical (some b) =
            some (row,w) := by
          dsimp only [domain] at found
          simp [matchedRecovery, h, found, scan, w]
        exact ⟨row, w, returned, matchedRecovery_explains pg v valid k src pair key returned⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ops,m,A,e,row,h,found,relation⟩)))

end DeviceBinding.AnonymousEnrollment

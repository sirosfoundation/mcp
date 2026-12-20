-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.SharedOpening

/-!
# Openings of BBS committed disclosures

The group-level form of `np2-commitments` for one shared commitment. Under the cyclic-group
premise for the nonidentity generator `Y₁`, the accepted scalar openings for any message are in
bijection with the nonidentity group points. Each credential's two proofs use the inverse
opening at the very same point in the conditional experiment.
-/

open OracleComp OracleSpec

namespace Socket

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- The nonidentity Pedersen commitment determines a unique accepted opening for each message. -/
noncomputable def commitmentOpeningEquiv (Y₀ Y₁ : G)
    (cyclic : Function.Bijective (fun o : F => o • Y₁)) (m : F) :
    {o : F // m • Y₀ + o • Y₁ ≠ 0} ≃ {p : G // p ≠ 0} :=
  ((Equiv.ofBijective (fun o : F => o • Y₁) cyclic).trans (Equiv.addLeft (m • Y₀))).subtypeEquiv
    fun _ => Iff.rfl

/-- The image in the opening equivalence is the actual commitment. -/
theorem commitmentOpeningEquiv_val (Y₀ Y₁ : G)
    (cyclic : Function.Bijective (fun o : F => o • Y₁)) (m : F)
    (o : {o : F // m • Y₀ + o • Y₁ ≠ 0}) :
    (commitmentOpeningEquiv Y₀ Y₁ cyclic m o).val = m • Y₀ + o.val • Y₁ := rfl

/-- Under uniform sampling on accepted openings, the BBS commitment has the uniform
nonidentity-point law. The scalar that opens it remains available for both witnesses. -/
theorem commitmentOpening_uniform (Y₀ Y₁ : G)
    (cyclic : Function.Bijective (fun o : F => o • Y₁)) (m : F)
    [SampleableType {o : F // m • Y₀ + o • Y₁ ≠ 0}] [SampleableType {p : G // p ≠ 0}] :
    (commitmentOpeningEquiv Y₀ Y₁ cyclic m <$> ($ᵗ {o : F // m • Y₀ + o • Y₁ ≠ 0})) =ᵈ
      ($ᵗ {p : G // p ≠ 0}) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (commitmentOpeningEquiv Y₀ Y₁ cyclic m).bijective

variable {SB SR WB WR AB AR TB TR CB CR ZB ZR PB PR : Type}
  {relB : SB → WB → Bool} {relR : SR → WR → Bool}

/-- The two fixed challenges may be different. The public data contains the same nonidentity
Pedersen commitment that is opened by both witnesses. Both proofs' local privacy premises must
cover their first messages and abort responses. -/
theorem jointAttemptAt_commitment (Y₀ Y₁ : G)
    (cyclic : Function.Bijective (fun o : F => o • Y₁)) (m₀ m₁ : F)
    [SampleableType {o : F // m₀ • Y₀ + o • Y₁ ≠ 0}]
    [SampleableType {o : F // m₁ • Y₀ + o • Y₁ ≠ 0}]
    [SampleableType {p : G // p ≠ 0}]
    (bbs : EntryProver SB WB AB TB CB ZB PB relB) (range : EntryProver SR WR AR TR CR ZR PR relR)
    (stmtB : {p : G // p ≠ 0} → SB) (stmtR : {p : G // p ≠ 0} → SR)
    (wB₀ : F → WB) (wR₀ : F → WR) (wB₁ : F → WB) (wR₁ : F → WR)
    (validB₀ : ∀ o ho, relB (stmtB ⟨m₀ • Y₀ + o • Y₁, ho⟩) (wB₀ o) = true)
    (validR₀ : ∀ o ho, relR (stmtR ⟨m₀ • Y₀ + o • Y₁, ho⟩) (wR₀ o) = true)
    (validB₁ : ∀ o ho, relB (stmtB ⟨m₁ • Y₀ + o • Y₁, ho⟩) (wB₁ o) = true)
    (validR₁ : ∀ o ho, relR (stmtR ⟨m₁ • Y₀ + o • Y₁, ho⟩) (wR₁ o) = true)
    (wiB : WIPerChallenge bbs) (wiR : WIPerChallenge range) (cB : CB) (cR : CR) :
    (($ᵗ {o : F // m₀ • Y₀ + o • Y₁ ≠ 0}) >>= fun o =>
      jointAttemptAt bbs range stmtB stmtR ⟨m₀ • Y₀ + o.val • Y₁, o.property⟩
        (wB₀ o.val) (wR₀ o.val) cB cR) =ᵈ
    (($ᵗ {o : F // m₁ • Y₀ + o • Y₁ ≠ 0}) >>= fun o =>
      jointAttemptAt bbs range stmtB stmtR ⟨m₁ • Y₀ + o.val • Y₁, o.property⟩
        (wB₁ o.val) (wR₁ o.val) cB cR) :=
  jointAttemptAt_sharedOpening bbs range stmtB stmtR
    (commitmentOpeningEquiv Y₀ Y₁ cyclic m₀) (commitmentOpeningEquiv Y₀ Y₁ cyclic m₁)
    (wB₀ ∘ Subtype.val) (wR₀ ∘ Subtype.val) (wB₁ ∘ Subtype.val) (wR₁ ∘ Subtype.val)
    (fun o => validB₀ o.val o.property) (fun o => validR₀ o.val o.property)
    (fun o => validB₁ o.val o.property) (fun o => validR₁ o.val o.property) wiB wiR cB cR

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.DateRange

/-! # The RP-5 entry with the BBS entry's shared commitment -/

open OracleComp OracleSpec

namespace Socket.DateRange

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : ℕ}

/-- The public shift of the very commitment used by the BBS entry. -/
def statementForCommitment (Y₀ Y₁ : G) (lo : F) (β : Digits n F) (hβ : β (Fin.last n) ≠ 0)
    (cyclic : Function.Bijective (fun o : F => o • Y₁)) (p : {p : G // p ≠ 0}) : Statement F G n where
  Y₀ := Y₀
  Y₁ := Y₁
  Cprime := p.val - lo • Y₀
  bases := β
  last_nonzero := hβ
  cyclic := cyclic

/-- Correct date digits satisfy the range relation with the same scalar opening. -/
theorem related_commitment (Y₀ Y₁ : G) (lo : F) (β : Digits n F) (hβ : β (Fin.last n) ≠ 0)
    (cyclic : Function.Bijective (fun o : F => o • Y₁)) (m o : F)
    (hp : m • Y₀ + o • Y₁ ≠ 0) (bits : Digits n Bool)
    (hbits : weighted β (Witness.mk bits 0).bit = m - lo) :
    Related (statementForCommitment Y₀ Y₁ lo β hβ cyclic ⟨m • Y₀ + o • Y₁, hp⟩) ⟨bits, o⟩ := by
  have hw : (Witness.mk bits o).bit = (Witness.mk bits 0).bit := rfl
  change weighted β (Witness.mk bits o).bit • Y₀ + o • Y₁ = m • Y₀ + o • Y₁ - lo • Y₀
  rw [hw, hbits, sub_smul]
  abel

variable [SampleableType F] [SampleableType G] [DecidableEq G]
  {SB WB AB TB CB ZB PB : Type} {relB : SB → WB → Bool}

/-- The range side uses the concrete RP-5 group equations. The remaining local witness
indistinguishability hypothesis applies only to BBS. The date-to-digit equation is stated for
each credential and the range statement uses the same commitment that is passed to the BBS side. -/
theorem jointAttemptAt_entry (Y₀ Y₁ : G) (lo : F) (β : Digits n F) (hβ : β (Fin.last n) ≠ 0)
    (cyclic : Function.Bijective (fun o : F => o • Y₁)) (m₀ m₁ : F)
    [SampleableType {o : F // m₀ • Y₀ + o • Y₁ ≠ 0}]
    [SampleableType {o : F // m₁ • Y₀ + o • Y₁ ≠ 0}]
    [SampleableType {p : G // p ≠ 0}]
    (bbs : EntryProver SB WB AB TB CB ZB PB relB) (stmtB : {p : G // p ≠ 0} → SB)
    (wB₀ wB₁ : F → WB) (bits₀ bits₁ : Digits n Bool)
    (validB₀ : ∀ o ho, relB (stmtB ⟨m₀ • Y₀ + o • Y₁, ho⟩) (wB₀ o) = true)
    (validB₁ : ∀ o ho, relB (stmtB ⟨m₁ • Y₀ + o • Y₁, ho⟩) (wB₁ o) = true)
    (validR₀ : weighted β (Witness.mk bits₀ 0).bit = m₀ - lo)
    (validR₁ : weighted β (Witness.mk bits₁ 0).bit = m₁ - lo)
    (wiB : WIPerChallenge bbs) (cB : CB) (cR : F) :
    let stmtR := statementForCommitment Y₀ Y₁ lo β hβ cyclic
    (($ᵗ {o : F // m₀ • Y₀ + o • Y₁ ≠ 0}) >>= fun o =>
      jointAttemptAt bbs entry stmtB stmtR ⟨m₀ • Y₀ + o.val • Y₁, o.property⟩
        (wB₀ o.val) ⟨bits₀, o.val⟩ cB cR) =ᵈ
    (($ᵗ {o : F // m₁ • Y₀ + o • Y₁ ≠ 0}) >>= fun o =>
      jointAttemptAt bbs entry stmtB stmtR ⟨m₁ • Y₀ + o.val • Y₁, o.property⟩
        (wB₁ o.val) ⟨bits₁, o.val⟩ cB cR) := by
  dsimp only
  refine jointAttemptAt_commitment Y₀ Y₁ cyclic m₀ m₁ bbs entry stmtB
    (statementForCommitment Y₀ Y₁ lo β hβ cyclic) wB₀ (Witness.mk bits₀) wB₁ (Witness.mk bits₁)
      validB₀ (fun o ho => ?_) validB₁ (fun o ho => ?_) wiB wiPerChallenge_entry cB cR
  · exact (relatedCheck_iff _ _).mpr (related_commitment Y₀ Y₁ lo β hβ cyclic m₀ o ho bits₀ validR₀)
  · exact (relatedCheck_iff _ _).mpr (related_commitment Y₀ Y₁ lo β hβ cyclic m₁ o ho bits₁ validR₁)

end Socket.DateRange

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDate
import Socket.Proofs.Priv.DateRangeJoint

/-! # The joint BBS and date-range law for the two group-level entries -/

open OracleComp OracleSpec

namespace Socket.BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ}

def Statement.withCommitment (s : Statement F G G₂ u) (p : Nonzero G) : Statement F G G₂ u :=
  { s with C := p.val }

def Witness.withOpening (w : Witness F G u) (o : F) : Witness F G u :=
  { w with opening := o }

/-- Reusing the opening of the committed scalar preserves the core's witness relation. -/
theorem related_withCommitment (s : Statement F G G₂ u) (w : Witness F G u) (h : Issued s w)
    (o : F) (hp : w.msg s.index • s.Y₀ + o • s.Y₁ ≠ 0) :
    Related (s.withCommitment ⟨_, hp⟩) (w.withOpening o) :=
  ⟨⟨h.signature_nonzero, h.e_nonzero, h.x_nonzero, h.signed_nonzero, h.signature_eq, h.key_eq⟩, hp, rfl⟩

variable [SampleableType F] [SampleableType G] [DecidableEq G]
  [SampleableType (Nonzero F)] [SampleableType (Nonzero G)]

/-- Exact joint privacy for fixed challenges, including the first message of a rejected BBS
response. Both concrete group-level entries use the same opening. This is the experiment on
the nonzero-randomizer path of the BBS entry. -/
theorem jointAttemptAt_bbsDate (s : Statement F G G₂ u) (hY : s.Y₁ ≠ 0)
    (w₀ w₁ : Witness F G u) (hw₀ : Issued s w₀) (hw₁ : Issued s w₁)
    [SampleableType {o : F // w₀.msg s.index • s.Y₀ + o • s.Y₁ ≠ 0}]
    [SampleableType {o : F // w₁.msg s.index • s.Y₀ + o • s.Y₁ ≠ 0}]
    (lo : F) (β : DateRange.Digits n F) (hβ : β (Fin.last n) ≠ 0)
    (bits₀ bits₁ : DateRange.Digits n Bool)
    (hbits₀ : DateRange.weighted β (DateRange.Witness.mk bits₀ 0).bit = w₀.msg s.index - lo)
    (hbits₁ : DateRange.weighted β (DateRange.Witness.mk bits₁ 0).bit = w₁.msg s.index - lo)
    (cB cR : F) :
    let stmtR := DateRange.statementForCommitment s.Y₀ s.Y₁ lo β hβ (s.cyclic ⟨s.Y₁, hY⟩)
    (($ᵗ {o : F // w₀.msg s.index • s.Y₀ + o • s.Y₁ ≠ 0}) >>= fun o =>
      jointAttemptAt entry DateRange.entry s.withCommitment stmtR
        ⟨w₀.msg s.index • s.Y₀ + o.val • s.Y₁, o.property⟩ (w₀.withOpening o.val) ⟨bits₀, o.val⟩
        cB cR) =ᵈ
    (($ᵗ {o : F // w₁.msg s.index • s.Y₀ + o • s.Y₁ ≠ 0}) >>= fun o =>
      jointAttemptAt entry DateRange.entry s.withCommitment stmtR
        ⟨w₁.msg s.index • s.Y₀ + o.val • s.Y₁, o.property⟩ (w₁.withOpening o.val) ⟨bits₁, o.val⟩
        cB cR) := by
  dsimp only
  exact DateRange.jointAttemptAt_entry s.Y₀ s.Y₁ lo β hβ (s.cyclic ⟨s.Y₁, hY⟩) _ _ entry
    s.withCommitment w₀.withOpening w₁.withOpening bits₀ bits₁
    (fun o ho => (relatedCheck_iff _ _).mpr (related_withCommitment s w₀ hw₀ o ho))
    (fun o ho => (relatedCheck_iff _ _).mpr (related_withCommitment s w₁ hw₁ o ho))
    hbits₀ hbits₁ wiPerChallenge_entry cB cR

end Socket.BbsDate

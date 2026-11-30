-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.BbsMeaning
import Agm.Proofs.RangeMeaning
import Agm.Link

/-!
# P3.7 Pedersen binding and the shared-commitment link

- `pedersenBinding`: two openings of one commitment agree or differ by an explicit relation;
- `link`: if a digit of the range witness is not a bit, `bitRel` is the relation; otherwise the
  range witness opens `D = C_b` to `lo + v` (L4) and the BBS witness opens it to `m_j` (the row
  `C̃_b`), and binding gives `m_j = lo + v` or the difference of the two openings as the relation.
-/

namespace Agm

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- **Pedersen binding** (`pedersenBindingStatement`). -/
theorem pedersenBinding : pedersenBindingStatement (F := F) (G := G) := by
  intro Y0 Y1 D m s m' s' h h'
  by_cases hm : m = m'
  · exact Or.inl hm
  · refine Or.inr ⟨sub_ne_zero.mpr hm, ?_⟩
    have e : m • Y0 + s • Y1 = m' • Y0 + s' • Y1 := h.symm.trans h'
    linear_combination (norm := module) e

variable {G2 GT CtxB CtxR : Type} [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT]

/-- **The shared-commitment link** (`linkStatement`). -/
theorem link (pd : Bbs.PairingData F G G2 GT) : linkStatement (CtxB := CtxB) (CtxR := CtxR) pd := by
  intro sB πB wB sR πR wR b hckB hrelB hckR hrelR hb hD hY0 hY1
  obtain ⟨hHL, -, -, -, -, -, -, hCcidx, -, hcidx, -⟩ := Bbs.checks_spec pd hckB
  have hC := (Bbs.rel_rows pd hckB hrelB).2.2 b hb
  rw [← Bbs.msgs_cidx wB hHL hCcidx hcidx b hb] at hC
  unfold linkRel
  cases hbr : Range.bitRel sR wR with
  | some p =>
      obtain ⟨a, c⟩ := p
      obtain ⟨ha, hrel⟩ := Range.bitRel_some hrelR hbr
      right
      rw [← hY0, ← hY1]
      exact ⟨ha, hrel⟩
  | none =>
      obtain ⟨-, hv, hDR⟩ := Range.bitRel_none_spec hckR hrelR hbr
      rw [hD, hY0, hY1] at hDR
      rcases pedersenBinding _ _ _ _ _ _ _ hC.symm hDR with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr h

end Agm

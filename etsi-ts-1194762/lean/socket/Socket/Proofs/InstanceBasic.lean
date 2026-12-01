-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Instance

/-!
# P1.1 The instance BBS plus date range: the slot bound and the pairs

`annexSlotBound`: slot 1 with the identity view has `ell = 1`. `annexCompatPairsIff`: with that
slot, the socket's compatible pairs are Theorem A's star pairs (`TranscriptPair` already requires
different challenges).
-/

namespace Socket

open Star

variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

/-- **`annexSlotBoundStatement`**. -/
theorem annexSlotBound [DecidableEq Chal] [Fintype Chal] :
    annexSlotBoundStatement (k := k) (Chal := Chal) := by
  intro i c
  refine ⟨by simp [annexSlots, slot1], ?_⟩
  have h : (Finset.univ.filter fun x => (annexSlots (k := k) (Chal := Chal) i).compat c x = false) =
      {c} := by
    ext x
    simp only [annexSlots, slot1, id, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, decide_eq_false_iff_not, not_not]
    exact eq_comm
  rw [h, Finset.card_singleton]
  rfl

/-- **`annexCompatPairsIffStatement`**. -/
theorem annexCompatPairsIff [DecidableEq Chal]
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexCompatPairsIffStatement A := by
  intro o π₂
  constructor
  · intro h i
    exact (h i).1
  · intro h i
    refine ⟨h i, ?_⟩
    simpa [annexSlots, slot1] using (h i).2.2.2

end Socket

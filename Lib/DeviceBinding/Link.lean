-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.ScalarMultiplication

/-! # The device-key link (A.7.2.11.1)

The folded limb commitments open to the finite device point Q. The verifier
commits publicly to H with zero blindings. Two accepting link responses
recover openings to the finite point Q + H, or exhibit a binding collision.
-/

@[expose] public section

namespace DeviceBinding

variable {F Tom P : Type*} [Field F] [AddCommGroup Tom] [Module F Tom] [AddCommGroup P]

def linkCommitments (C_Q C_H C_W : Tom × Tom) : PACommitments Tom :=
  ⟨C_Q.1, C_Q.2, C_H.1, C_H.2, C_W.1, C_W.2⟩

/-- Anchor the link's first two points to the independently opened points Q and H. -/
def linkAnchoredOpenings (Q H blindQ : F × F) (o : PAOpenings F) : PAOpenings F :=
  { o with aX := (Q.1, blindQ.1), aY := (Q.2, blindQ.2), bX := (H.1, 0), bY := (H.2, 0) }

/-- The point-addition link binds its output commitments to the finite sum `Q + H`,
or yields an explicit pair of different values opening one Tom-256 commitment. -/
theorem linkExtract_chord {GT HT : Tom} {Q H : P} {C_Q C_W : Tom × Tom} {blindQ : F × F}
    {ann : PAAnnouncement Tom} {e0 e1 : F} {r0 r1 : PAResponse F}
    (model : AffineChordModel F P) (hQ : Q ≠ 0) (hH : H ≠ 0)
    (hOpenQ : tomCommitPoint GT HT (model.coordinates Q) blindQ = C_Q)
    (h0 : PAVerify GT HT
      (linkCommitments C_Q (tomCommitPoint GT HT (model.coordinates H) (0, 0)) C_W) ann e0 r0)
    (h1 : PAVerify GT HT
      (linkCommitments C_Q (tomCommitPoint GT HT (model.coordinates H) (0, 0)) C_W) ann e1 r1)
    (he : e0 ≠ e1) (h3 : (3 : F) ≠ 0) :
    let w := paExtract e0 e1 r0 r1
    let o := paCoordinateOpenings w ((model.coordinates Q).2, blindQ.2)
    let expected := linkAnchoredOpenings (model.coordinates Q) (model.coordinates H) blindQ o
    ((Q + H) ≠ 0 ∧
      tomCommitPoint GT HT (model.coordinates (Q + H)) (o.sX.2, o.sY.2) = C_W) ∨
      ∃ pair ∈ (w.u1Left, w.u1Right) :: o.comparisons expected, TomBindingCollision GT HT pair.1 pair.2 := by
  let w := paExtract e0 e1 r0 r1
  let o := paCoordinateOpenings w ((model.coordinates Q).2, blindQ.2)
  let expected := linkAnchoredOpenings (model.coordinates Q) (model.coordinates H) blindQ o
  change ((Q + H) ≠ 0 ∧
    tomCommitPoint GT HT (model.coordinates (Q + H)) (o.sX.2, o.sY.2) = C_W) ∨
    ∃ pair ∈ (w.u1Left, w.u1Right) :: o.comparisons expected, TomBindingCollision GT HT pair.1 pair.2
  have hQY := congrArg Prod.snd hOpenQ.symm
  rcases paExtract_chord he h0 h1 h3 hQY with ⟨hOpens, hChord⟩ | collision
  · have hExpected : PAOpens GT HT
      (linkCommitments C_Q (tomCommitPoint GT HT (model.coordinates H) (0, 0)) C_W) expected := by
      exact ⟨congrArg Prod.fst hOpenQ.symm, hQY, rfl, rfl, hOpens.sX, hOpens.sY⟩
    rcases paAlign_chord hOpens hExpected hChord with anchored | ⟨pair, hp, hc⟩
    · obtain ⟨hFinite, actual⟩ := model.addition hQ hH anchored.xDistinct
      have hSum := actual.sum_unique anchored
      refine Or.inl ⟨hFinite, ?_⟩
      rw [hSum]
      exact Prod.ext hOpens.sX.symm hOpens.sY.symm
    · exact Or.inr ⟨pair, List.mem_cons_of_mem _ hp, hc⟩
  · exact Or.inr ⟨(w.u1Left, w.u1Right), List.mem_cons_self, collision⟩

end DeviceBinding

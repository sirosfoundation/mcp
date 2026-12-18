-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateCall

/-! Inspect the native DATE reader on its two actual transcripts. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable (d : DateRangePortConfig 1) (pg : PedGens BlsG1)
  (s : DateRangePortStatement) (a b : DateProof)

/-- On a compatible pair, the native reader returns either the canonical
packed value and its own opening, or a tested relation on the generators. -/
theorem reader_cases (pair : (d.fs pg).TranscriptPair s a b) :
    (∃ z : BLSScalar × BLSScalar,
      d.extract pg s a b = .inl ([z], (z.1.val,z.2)) ∧ Opens pg s.commitment z ∧
        d.lo ≤ z.1.val ∧ z.1.val ≤ d.hi) ∨
    (∃ e : BLSScalar × BLSScalar, d.extract pg s a b = .inr e ∧
      e.1 ≠ 0 ∧ e.1 • pg.Y0 + e.2 • pg.Y1 = 0) := by
  have result := d.sound pg pair
  generalize d.extract pg s a b = r at result ⊢
  cases r with
  | inr e => exact .inr ⟨e, rfl, result⟩
  | inl t =>
    obtain ⟨ops,w⟩ := t
    obtain ⟨opens,rel⟩ := result
    have h := rel (by
      change (ops.map Prod.fst).length = 1
      rw [List.length_map]
      exact (List.Forall₂.length_eq opens).symm)
    change ops = [((↑w.1 : BLSScalar),w.2)] ∧ d.lo ≤ w.1 ∧ w.1 ≤ d.hi at h
    obtain ⟨rfl,lo,hi⟩ := h
    left
    refine ⟨(↑w.1,w.2), ?_, ?_, ?_, ?_⟩
    · simp [d.packed_val hi]
      rfl
    · cases opens with | cons hd _ => exact hd
    · change d.lo ≤ (↑w.1 : BLSScalar).val
      rwa [d.packed_val hi]
    · change (↑w.1 : BLSScalar).val ≤ d.hi
      rwa [d.packed_val hi]

end DeviceBinding.SharpDate

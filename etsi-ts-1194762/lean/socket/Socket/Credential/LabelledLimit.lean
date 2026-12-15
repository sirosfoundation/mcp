-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.LabelledCommitment
import Socket.Credential.KnowledgeBits
import Socket.Credential.AsymptoticLoss

/-! # A negligible uniform bound for fixed messages need not survive setup selection

The modified family preserves a single negligible bound for every
pair selected independently of setup. The gap for a selector reading
the setup is maximal at each parameter. Binding transports by Label.binding. -/

namespace Socket.Credential.Disclosure.Abstract.Commitment.Label

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Individual.BitTape

variable {F R U G : ℕ → Type} (c : ∀ n, Commitment (F n) (R n) (U n) (G n))
    (label : ∀ n, F n → Option (Bits n))

def FixedHiding : Prop :=
  ∃ ε : ℕ → ℝ≥0∞, negligible ε ∧
    ∀ n a b, distance ((c n).single a) ((c n).single b) ≤ ε n

def markedAt (n : ℕ) := marked (c n) ($ᵗ Bits n) (label n)

theorem uniformlyFixed (h : FixedHiding c) : FixedHiding (markedAt c label) := by
  obtain ⟨ε,small,le⟩ := h
  refine ⟨_,negligible_add small
    (negligible_add inverseTwoPow_negligible inverseTwoPow_negligible),?_⟩
  intro n a b
  refine (fixedUniform (c n) (label n) a b).trans (add_le_add (le n a b) ?_)
  simp [Bits,two_mul]

theorem selectorGap (h : FixedHiding c)
    (a : ∀ n, F n) (v : ∀ n, Bits n → F n)
    (ha : ∀ n, label n (a n) = none) (hv : ∀ n i, label n (v n i) = some i) :
    FixedHiding (markedAt c label) ∧
      ∀ n, distance ((markedAt c label n).single (a n))
        ((markedAt c label n).chosen (fun z => v n z.2)) = 1 :=
  ⟨uniformlyFixed c label h,fun n =>
    selected (c n) _ (label n) (a n) (v n) (ha n) (hv n)⟩

end Socket.Credential.Disclosure.Abstract.Commitment.Label

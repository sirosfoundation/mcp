-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayExact

/-! Public sampling of the Boolean indicating a returned sibling triple.
At each role an independent uniform index skips the retained raw word.
Distinct words may still give the same scalar. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open ENNReal

private theorem skipped {n : ℕ} [NeZero n] {D : Type} [DecidableEq D]
    (f : Fin (n+1) → D) (a : Fin (n+1)) :
    Pr{let j ← $ᵗ Fin n}[f (a.succAbove j) = f a] = fee f a := by
  rw [SampleableType.prEvent_uniformSample,fee,Fintype.card_fin,Fintype.card_fin,
    Nat.add_sub_cancel]
  apply congrArg (fun x : ℕ => (x : ℝ≥0∞) / n)
  refine Finset.card_bij (fun i _ => a.succAbove i) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_erase.mpr ⟨a.succAbove_ne j,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩⟩
  · intro _ _ _ _ eq
    exact Fin.succAbove_right_injective eq
  · intro b hb
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hb
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp mem).2⟩,rfl⟩

private abbrev Rest := Fin (2^384-1)
private instance : NeZero (2^384-1 : ℕ) := ⟨by decide⟩

def changed (a : FieldWord) : ProbComp Bool :=
  (fun j : Rest => decide
    (scalarAnswer (Fin.succAbove (n := 2^384-1) a j) ≠ scalarAnswer a)) <$> ($ᵗ Rest)

private def both (P Q : ProbComp Bool) : ProbComp Bool := do
  let x ← P
  let y ← Q
  pure (x && y)

def returnBit (a : Words) : ProbComp Bool :=
  both (changed (a 0)) (both (changed (a 1)) (changed (a 2)))

theorem changed_rate (a : FieldWord) :
    Pr{let b ← changed a}[b = true] = 1 - fee scalarAnswer a := by
  rw [changed,prEvent_map]
  simp only [decide_eq_true_iff,ne_eq]
  rw [prEvent_not_eq_one_sub]
  exact congrArg (fun x : ℝ≥0∞ => 1 - x) (skipped (n := 2^384-1) scalarAnswer a)

private theorem both_rate (P Q : ProbComp Bool) :
    Pr{let b ← both P Q}[b = true] =
      Pr{let b ← P}[b = true] * Pr{let b ← Q}[b = true] := by
  simpa only [both,prEvent_norm,Bool.and_eq_true] using
    (prEvent_bind_bind_and P Q (fun x => x = true) (fun y => y = true))

theorem returnBit_rate (a : Words) :
    Pr{let b ← returnBit a}[b = true] = ∏ i : Fin 3, (1 - fee scalarAnswer (a i)) := by
  rw [returnBit,both_rate,both_rate,changed_rate,changed_rate,changed_rate,Fin.prod_univ_three,
    mul_assoc]

end DeviceBinding.SharpDate.Replay.HonestRun

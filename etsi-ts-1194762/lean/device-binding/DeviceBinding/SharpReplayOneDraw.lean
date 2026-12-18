-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayRows
import Socket.FirstAccepting.Round

/-! Each successful fixed-tape run uses the first raw alternative in
each pool. The pool excludes the original raw word, even if a different
word gives the same scalar. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

namespace HonestRun
open Rewinding

section General
variable {C : Type} [Fintype C] [DecidableEq C]

private theorem pool_size (a : C) :
    (pool a).length = Fintype.card C - 1 := by
  rw [← length_pool_add_one a,Nat.add_sub_cancel]

private theorem pool_nonempty (a : C) (card : 1 < Fintype.card C) : 1 ≤ (pool a).length := by
  rw [pool_size]
  omega

omit [Fintype C] [DecidableEq C] in
private theorem all_good (g : C → Bool) (hg : ∀ u, g u = true)
    (l : List C) : l.countP g = l.length := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [hg,ih]

private theorem draw_one (a : C) (card : 1 < Fintype.card C)
    (g : C → Bool) (hg : ∀ u, g u = true)
    {l} (mem : l ∈ support (ProbComp.drawUntil g 1 (pool a))) :
    l.length = 1 := by
  have E := ProbComp.countP_of_mem_support_drawUntil g (pool a).length 1 (pool a) rfl l mem
  rw [all_good g hg,all_good g hg,min_eq_left (pool_nonempty a card)] at E
  exact E

end General

variable {C U : Type} [Fintype C] [DecidableEq C] {n m : ℕ}
    (T : (Fin n → C) → U) (idx : Fin m → U → Option (Fin n))
    (ver : Fin m → U → C → Bool) (i : Fin m) (c : Fin n → C) (j : Fin n) (s : ℕ)

local notation "G" => goodX T idx ver i c j
local notation "R" => StateT.run (simulateQ (coins (S := ℕ) + counted T) (poolRound idx ver i c j)) s

theorem single (card : 1 < Fintype.card C) (good : ∀ u, G u = true)
    {z} (hz : z ∈ support R) :
    z.2 = s+1 ∧ ∃ a v, z.1 = some (a,v) ∧ a ≠ c j := by
  have len := all_good _ good (pool (c j))
  constructor
  · rw [poolRound_counted,support_map] at hz
    obtain ⟨l,hl,rfl⟩ := hz
    exact congrArg (s + ·) (draw_one _ card _ good hl)
  · have hs := poolRound_isSome T idx ver i c j hz
    rw [len,decide_eq_true (pool_nonempty _ card)] at hs
    obtain ⟨⟨a,v⟩,ha⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨a,v,ha,(poolRound_sound T idx ver i c j hz ha).1⟩

theorem uniform_other (good : ∀ u, G u = true)
    {a : C} (ha : a ≠ c j) :
    Pr{let z ← R}[∃ v, z.1 = some (a,v)] =
      ((Fintype.card C - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := FirstAccepting.poolRound_firstAccepted_eq T idx ver i c j s (mem_pool.mpr ha) (good a)
  rw [all_good _ good,pool_size] at h
  exact h

end HonestRun
end DeviceBinding.SharpDate.Replay

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayOneDraw

/-! Exact conditional loss for one comparison of projected values.
The excluded centre itself is removed before counting. -/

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

def others {C D : Type} [Fintype C] [DecidableEq C] [DecidableEq D]
    (f : C → D) (a : C) : Finset C :=
  (Finset.univ.filter (fun b => f b = f a)).erase a

private def word {C U : Type} (a : C) (z : Option (C × U) × ℕ) :=
  (z.1.map Prod.fst).getD a


variable {C U : Type} [Fintype C] [DecidableEq C] {n m : ℕ}
    (T : (Fin n → C) → U) (idx : Fin m → U → Option (Fin n))
    (ver : Fin m → U → C → Bool) (i : Fin m) (c : Fin n → C) (j : Fin n) (s : ℕ)

local notation "G" => goodX T idx ver i c j
local notation "R" => StateT.run (simulateQ (coins (S := ℕ) + counted T) (poolRound idx ver i c j)) s

theorem price {D : Type} [DecidableEq D] (f : C → D)
    (card : 1 < Fintype.card C) (good : ∀ u, G u = true) :
    Pr{let z ← R}[¬ ∃ y, z.1 = some y ∧ f y.1 ≠ f (c j)] =
      ((others f (c j)).card : ℝ≥0∞) / ((Fintype.card C - 1 : ℕ) : ℝ≥0∞) := by
  let a := c j
  have pay : ∀ b ∈ others f a, Pr{let v ← word a <$> R}[v = b] =
      ((Fintype.card C - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro b hb
    rw [prEvent_map,← uniform_other T idx ver i c j s good
      (show b ≠ c j from (Finset.mem_erase.mp hb).1)]
    refine prEvent_congr_of_support _ _ _ fun z hz => ?_
    obtain ⟨_,u,v,eq,_⟩ := single T idx ver i c j s card good hz
    simp [word,eq]
  trans Pr{let v ← word a <$> R}[v ∈ others f a]
  · rw [prEvent_map]
    refine prEvent_congr_of_support _ _ _ fun z hz => ?_
    obtain ⟨_,u,v,eq,hne⟩ := single T idx ver i c j s card good hz
    simp [word,eq,others,a,hne]
  · rw [prEvent_eq_tsum_ite,tsum_fintype,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    rw [Finset.sum_congr rfl pay,Finset.sum_const,nsmul_eq_mul]
    rfl

end HonestRun
end DeviceBinding.SharpDate.Replay

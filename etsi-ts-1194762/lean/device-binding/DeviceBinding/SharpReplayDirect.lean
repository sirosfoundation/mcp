-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplaySequence
import Socket.FirstAccepting.Centre

/-! Exact count and conditional first-accepting success when every
changed reply passes the verifier, with a matching finite union bound. -/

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

variable {C D U : Type} [Fintype C] [DecidableEq C] [DecidableEq D] {n m : ℕ}
    (T : (Fin n → C) → U) (idx : Fin m → U → Option (Fin n))
    (ver : Fin m → U → C → Bool) (compat : Fin m → C → C → Bool)
    (f : C → D) (loc : Fin m → Fin n) (c : Fin n → C)

noncomputable def fee (a : C) : ℝ≥0∞ :=
  ((others f a).card : ℝ≥0∞) / ((Fintype.card C - 1 : ℕ) : ℝ≥0∞)

def eligible (z : Option (Fin m → C × U) × ℕ) :=
  ∃ rs, z.1 = some rs ∧ FirstAccepting.keep idx compat (c,T c,rs) = true

local notation "rounds" => roundAt idx ver c (T c)
local notation "law" => StateT.run (simulateQ (coins (S := ℕ) + counted T) (untilFail rounds)) 1
local notation "event" => eligible T idx compat c

theorem row_analysis
    (card : 1 < Fintype.card C)
    (flip : ∀ i a b, compat i a b = false ↔ f b = f a)
    (positions : ∀ i, idx i (T c) = some (loc i))
    (good : ∀ i a, goodX T idx ver i c (loc i) a = true) :
    (∀ z ∈ support law, z.2 = 1 + m) ∧
    Pr{let z ← law}[event z] = ∏ i, (1 - fee f (c (loc i))) ∧
    Pr{let z ← law}[¬ event z] ≤ ∑ i, fee f (c (loc i)) := by
  let ok (i : Fin m) (y : C × U) := f y.1 ≠ f (c (loc i))
  have count : ∀ z ∈ support law, z.2 = 1 + m := by
    intro z hz
    refine (single_sequence T (rounds) ?_ 1 z hz).1
    intro i s u hu
    rw [roundAt,positions] at hu
    obtain ⟨len,_,_,someVal,_⟩ := single T idx ver i c (loc i) s card (good i) hu
    exact ⟨len,by rw [someVal]; rfl⟩
  have one (i : Fin m) (s : ℕ) :
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (rounds i)).run s}[
        ¬ ∃ y, z.1 = some y ∧ ok i y] = fee f (c (loc i)) := by
    rw [roundAt,positions]
    exact price T idx ver i c (loc i) s f card (good i)
  have he : event = (fun z => ∃ rs, z.1 = some rs ∧ ∀ i, ok i (rs i)) := by
    funext z
    have hc (i : Fin m) (a b : C) : compat i a b = true ↔ f b ≠ f a := by
      simpa using (not_congr (flip i a b))
    simp [eligible,FirstAccepting.keep,positions,List.all_eq_true,hc,ok]
  refine ⟨count,?_,?_⟩
  · rw [he]
    refine product T (rounds) ok _ ?_ 1
    intro i s
    rw [← one i s,prEvent_not_eq_one_sub,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (prEvent_le_one _)]
  · rw [he]
    exact FirstAccepting.sequenceFailure_le T (rounds) ok _ (fun i s => (one i s).le) 1

end HonestRun
end DeviceBinding.SharpDate.Replay

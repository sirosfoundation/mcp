-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayDirect
import DeviceBinding.SharpReplayFibre

/-! No guessing charge in fixed-tape first-accepting replay. The only
losses at any given row are raw alternatives with an unchanged scalar. -/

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

abbrev Picks := Option (Fin 3 → FieldWord × Run) × ℕ
abbrev Candidate := Saved × ℕ

noncomputable def maximum : ℝ≥0∞ :=
  ((BbsDate.ell - 1 : ℕ) : ℝ≥0∞) / ((Fintype.card FieldWord - 1 : ℕ) : ℝ≥0∞)

theorem fee_le (a : FieldWord) : fee scalarAnswer a ≤ maximum := by
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  rw [others,Finset.card_erase_of_mem (by simp)]
  exact Nat.sub_le_sub_right (scalar_bound a) 1

theorem fee_max : fee scalarAnswer 0 = maximum := by
  rw [fee,maximum,others,Finset.card_erase_of_mem (by simp),scalar_maximum]

noncomputable def rate (c : Row) : ℝ≥0∞ :=
  ∏ i : Fin 3, (1 - fee scalarAnswer (c (atSlot i)))


variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d)


local notation "V" => setting p d n hash
local notation "F" => table p d n hash cyclic w r
local notation "idx" => fun (i : Fin 3) (z : Run) => RunOut.idx z i
local notation "ver" => verRun (q := 6) V

noncomputable def runAt (c : Row) : ProbComp Picks :=
  (simulateQ (coins (S := ℕ) + counted F)
    (untilFail (roundAt (idx) (ver) c (F c)))).run 1

local notation "cmp" => fun (i : Fin 3) => PairSlot.compat (slots i)
local notation "run" => runAt p d n hash cyclic w r
local notation "passed" => eligible F (idx) (cmp)

theorem row_price (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) (c : Row) :
    (∀ z ∈ support (run c), z.2 = 4) ∧
    Pr{let z ← run c}[passed c z] = rate c ∧
    Pr{let z ← run c}[¬ passed c z] ≤ 3 * maximum := by
  have card : 1 < Fintype.card FieldWord := by rw [Fintype.card_fin]; decide
  obtain ⟨len,law,miss⟩ := row_analysis F (idx) (ver) (cmp) scalarAnswer atSlot c
    card incompatible (fun i => rfl) (fun i => alternate p d n hash cyclic w r x ready i c)
  refine ⟨len,law,miss.trans ?_⟩
  refine (Finset.sum_le_sum (fun i _ => fee_le (c (atSlot i)))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_rfl

end HonestRun
end DeviceBinding.SharpDate.Replay

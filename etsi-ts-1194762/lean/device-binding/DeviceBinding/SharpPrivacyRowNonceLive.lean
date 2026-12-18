-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRowNonce

/-! Average over the current 32-octet nonce, sampled after a successful
signing response. The previous nonce is fixed and its reply is retained.
The positive cutoff is on public simulation trials only. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

open Sampled Honest.Online
namespace Row

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32) (word : FieldWord)

local notation "P" => Fixture.sharp b
local notation "D" => Fixture.request
local notation "N" => Replay.nonce32 m
local notation "W" => Fixture.tag b

open Keyed.Live

variable [DecidableEq Address]
local notation "A" => cell b hash m
local notation "T" => initial b hash m word
local notation "M" => index b hash m
local notation "L" => listing b hash m
local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => PairTest.second b
local notation "S" => scope b hash m word
local notation "K" => Supplied.Anchored.kernel M L

omit [DecidableEq Address] in
theorem nonce_mass (p : Parameters) :
    Pr{let n ← nonce p}[n = N] = ((2 : ℝ≥0∞)^256)⁻¹ := by
  rw [nonce,prEvent_map]
  refine (prEvent_congr _ _ (fun j => j = m) (fun _ => Replay.nonce_inj.eq_iff)).trans ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp only [Replay.Nonce32,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

omit [DecidableEq Address] in
theorem row_fee (t : ℕ) :
    Supplied.timeoutFee 1 t = (7 / 8 : ℝ≥0∞)^t := by
  have E : (7 : ℝ≥0∞) / 8 + 8⁻¹ = 1 := by
    rw [← one_div,div_eq_mul_inv,div_eq_mul_inv,← add_mul,show (7 : ℝ≥0∞)+1 = 8 by norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by finiteness)
  have F : (1 : ℝ≥0∞) - 8⁻¹ = 7 / 8 := by
    exact E ▸ ENNReal.add_sub_cancel_right (show (8 : ℝ≥0∞)⁻¹ ≠ ⊤ by simp)
  unfold Supplied.timeoutFee
  rw [show (((1 + 1 : ℕ) : ℝ≥0∞)^3) = 8 by norm_num,F]

noncomputable def nonceFee (t : ℕ) : ℝ≥0∞ :=
  (7 / 8 : ℝ≥0∞)^(t+1) / ((blsOrder : ℝ≥0∞) * 2^256)

theorem nonce_mean (t : ℕ) (p : Parameters)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1)) :
    average (nonce p) (nonceCharge b hash m word t p) ≤ nonceFee t := by
  have H := Supplied.sparse (nonce p) (fun n => n = N) (nonceCharge b hash m word t p)
    0 (Supplied.timeoutFee 1 (t+1) / blsOrder)
    (fun n h => (out_zero b hash m word n h t p).le)
    (fun n _ => (per_nonce_bound b hash m word n t p cyclic).trans_eq (zero_add _).symm)
  rw [zero_add,nonce_mass,row_fee] at H
  refine H.trans_eq ?_
  simp only [nonceFee,div_eq_mul_inv]
  rw [mul_assoc,ENNReal.mul_inv]
  all_goals right; finiteness

theorem nonce_fee_bound (t : ℕ) :
    Timeout.fee S R (nonceCharge b hash m word t) ≤ nonceFee t := by
  unfold Timeout.fee
  refine (mul_le_of_le_one_left' tsub_le_self).trans ?_
  exact average_le _ _ (fun k _ =>
    nonce_mean b hash m word t ((R).parameters k) (R).cyclic)

theorem nonce_live (i : Inputs ℕ) (which : i = I ∨ i = J) (t : ℕ) :
    tv ((fun z => Timeout.includeReal (verifier S R z)) <$>
        (R).sampled ((R).replayHolder (plan S i))) (Timeout.retained S R K (t+1)) ≤
      nonceFee t := by
  have ok : ∀ p, (R).Installed p → good S R i p := by
    intro p hp
    obtain ⟨left,right⟩ := plans b hash m word p hp
    rcases which with rfl | rfl
    · exact left
    · exact right
  let : MeasurableSpace Timeout.Retained := ⊤
  have E := (projected S R i).map Timeout.includeReal
  rw [Functor.map_map] at E
  rw [tv,measureETVDist_congr E EvalDistEq.rfl]
  exact (Timeout.joint_price S R i K (t+1) _ ok (nonce_local b hash m word t)
    (nonce_rate b hash m word t)).trans_le (nonce_fee_bound b hash m word t)

end Row

end DeviceBinding.SharpDate.Privacy

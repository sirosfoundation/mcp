-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRowIndex

/-! The public commitment metadata makes the old reply irrelevant on
all but at most one commitment. The exact cache is still retained. A
wallet guard failure costs one trial, and a signing refusal needs none.
These estimates count trials only. -/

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
theorem fee_one (t : ℕ) :
    Supplied.Anchored.fee 1 t = Supplied.timeoutFee 1 (t+1) / blsOrder := by
  simp [Supplied.Anchored.fee,div_eq_mul_inv]

omit [DecidableEq Address] in
theorem work_one :
    1 + (Supplied.work 1 - 1) * ((1 : ℝ≥0∞) / blsOrder) =
      1 + 7 / (blsOrder : ℝ≥0∞) := by
  have E : Supplied.work 1 = 7 + 1 := by norm_num [Supplied.work]
  rw [E,ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  simp [div_eq_mul_inv]

/-- Every current nonce, even the earlier one. The expected count
is computed by the sum of the actual public timeout probabilities. -/
theorem anchored (p : Parameters) (n : PluginNonce)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (x : BLSScalar) (ready : Honest.Ready p D w x) :
    (∑' t, Pr{let z ← K t p D n hash cyclic T}[z = none]) ≤
      1 + 7 / (blsOrder : ℝ≥0∞) ∧
    ∀ t, tv (K (t+1) p D n hash cyclic T)
        (some <$> observed p D n hash cyclic w x T) ≤
      Supplied.timeoutFee 1 (t+1) / blsOrder := by
  have hs := sound b hash m
  have hl := listed b hash m word p D n
  have hk := known b hash m word n
  have size : [A].length ≤ 1 := le_rfl
  refine ⟨?_,fun t => ?_⟩
  · rw [← work_one]
    exact Supplied.Anchored.cost_bound p D n hash cyclic T w x M [A] ready hs hl hk size
  · rw [← fee_one]
    exact Supplied.Anchored.tv_bound p D n hash cyclic T w x M [A] ready hs hl hk size t

theorem anchored_live (i : Inputs ℕ) (which : i = I ∨ i = J) (t : ℕ) :
    tv ((fun z => Timeout.includeReal (verifier S R z)) <$>
        (R).sampled ((R).replayHolder (plan S i))) (Timeout.retained S R K (t+1)) ≤
      Supplied.timeoutFee 1 (t+1) / blsOrder ∧
    tv (some <$> coinReal S R i) (Timeout.simulate S R K (t+1)) ≤
      Supplied.timeoutFee 1 (t+1) / blsOrder := by
  rw [← fee_one]
  refine Supplied.Anchored.live M L S R 1 (sound b hash m) (prepared b hash m word)
    t i (fun p hp => ?_)
  obtain ⟨left,right⟩ := plans b hash m word p hp
  rcases which with rfl | rfl
  · exact left
  · exact right

theorem anchored_common (side : Bool) (t : ℕ) :
    tv (Common.Capped.embed <$> Common.sampled S R I J side)
      (Common.Capped.simulate S R I J K (t+1)) ≤
      Supplied.timeoutFee 1 (t+1) / blsOrder := by
  rw [← fee_one]
  exact Supplied.Anchored.common M L S R 1 (sound b hash m) (prepared b hash m word)
    t I J side (plans b hash m word)

end Row

end DeviceBinding.SharpDate.Privacy

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpKeyedExactBound
import DeviceBinding.SharpHonestMonitored

/-! A same-run success test for the honest raw client. All signer and
wallet coins used by the test are challenger data. The report function
itself only consumes the public inputs and the retained replay. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal

theorem price_bind {A B : Type} (X : ProbComp A) (Y : A → ProbComp B)
    (event good : B → Prop) (ε : ℝ≥0∞)
    (bound : ∀ a, Pr{let z ← Y a}[event z] ≤ Pr{let z ← Y a}[good z] * ε) :
    Pr{let z ← X >>= Y}[event z] ≤ Pr{let z ← X >>= Y}[good z] * ε := by
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun i => ?_
  rw [mul_assoc]
  exact mul_le_mul_right (bound i) _

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)


def Passes (z : Scored Raw d) : Prop :=
  Success p d hash x policy m pk z.1.1

def Returned (z : Scored Raw d) : Prop :=
  ∃ (a : Entry Raw), ∃ n r saved, z.1.1.log = [a] ∧ z.1.1.nonce = some n ∧
    z.2 = some r ∧ z.1.2.1 = some saved ∧
    readRecorded p d hash z.1.1 = some saved.1 ∧
    ExactDelivery p d n hash (credential h a.input a.reply) r x policy [a] saved

variable [DecidableEq Address] (ε : ℝ≥0∞)
local notation "S" => scored p d hash cyclic x policy m pk h nonce start
local notation "Pass" => Passes p d hash x policy m pk
local notation "Ret" => Returned p d hash x policy h

/-- This hypothesis refers only to the honest three-read replay, with
no signing or wallet failure folded into it. -/
def PairPrice : Prop :=
  ∀ (n : PluginNonce) (w : Credential) (r : Draw d),
    Eligible p d w r.t r.rho x →
    Pr{let z ← Replay.trial p d n hash start (Replay.threeCalls p d n hash cyclic w r) 3}[
      ¬ Replay.Found p d n hash z.1.1 z.1.2] ≤ ε

theorem empty_price : PairPrice p d hash cyclic x (fun _ => none) (9 * Replay.scalarFee) := by
  intro n w r ok
  let P := Replay.threeCalls p d n hash cyclic w r
  have bound := Replay.empty_missing p d n hash P 3 x (Replay.three_budget p d n hash cyclic w r)
  rw [Replay.factor_loss] at bound
  norm_num only [Nat.cast_ofNat,show (3:ℝ≥0∞) + 6 = 9 by norm_num] at bound
  exact (prEvent_mono_of_support _ _ _
    (fun z hz bad => ⟨Replay.three_pass p d n hash cyclic w r _ x ok _ hz,bad⟩)).trans bound

end DeviceBinding.SharpDate.Keyed.Live

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecReplayExample

/-! The visible success bit is interpreted by a supported underlying
audit, without showing the private replay data to the observer. -/

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online Online.Common OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
open SharpDate.Replay.HonestRun (hitRate hitRate_pos)
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : SharpDate.Fixture.Basis) (hash : Digest 5 2 2)
    (nonce : Config 5 2 2 → ProbComp PluginNonce) [DecidableEq (Address 5 2 2)]
    (side : Bool)
local notation "R" => registration b
local notation "I" => holder b false
local notation "J" => holder b true
local notation "E" => (fun _ : Address 5 2 2 => (none : Option FieldWord))
local notation "T" => seen R hash (fun _ => I) (fun _ => J) nonce (fun _ => E) side

def ReplaySuccess (z : View 5 2 2 BLSScalar × ℕ × Bool) : Prop :=
  TwoRows b z.1 ∧ ReachedWith Passed z.1 ∧ z.2 = (4,true) ∧
  ∃ k ∈ support keys, let p := (R).parameters k
    ∃ y ∈ support (auditReal p hash (R).cyclic k policy I J (nonce p) E side),
      Privacy.Audit.display y = z ∧ Attributed p hash k policy I J (nonce p) E side y

local notation "Test" => ReplaySuccess b hash nonce side

theorem replay_iff {z} (hz : z ∈ support T) : Test z ↔ z.2.2 = true := by
  constructor
  · intro test
    exact congrArg Prod.snd test.2.2.1
  · intro bit
    have hist := observed_rows b hash nonce (fun _ => E) side hz Passed
    rw [seen,mem_support_bind_iff] at hz
    obtain ⟨k,hk,hz⟩ := hz
    rw [support_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    let p := (R).parameters k
    have out := (auditReal_attributed p hash (R).cyclic k policy I J (nonce p) E side
      ((R).setup k) (admitted b false _ ((R).installed k)) (admitted b true _ ((R).installed k))
      hy).mp (Option.isSome_iff_ne_none.mp bit)
    have facts : ReachedWith Passed y.1 ∧ y.2.2 = 4 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,log,_,_,_,shown,pass,_,_,_,_,_,_,four,_⟩ := out
      exact ⟨⟨by rw [log]; rfl,by rw [shown]; exact pass⟩,four⟩
    exact ⟨hist facts.1,facts.1,Prod.ext facts.2 bit,k,hk,y,hy,rfl,out⟩

theorem sampled_replay_rate :
    Pr{let z ← T}[Test z] = (1 - fee) ^ 5 * hitRate := by
  refine (prEvent_congr_of_support _ _ (fun z => z.2.2 = true)
    (fun z hz => replay_iff b hash nonce side hz)).trans ?_
  rw [seen,prEvent_bind_eq_tsum]
  conv_rhs =>
    rw [← one_mul ((1 - fee) ^ 5 * hitRate)]
    lhs
    rw [← tsum_prEvent_eq_one keys]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun k => congrArg (HMul.hMul _) ?_
  rw [prEvent_map]
  refine Eq.trans ?_ (replay_rate b hash nonce side k)
  exact prEvent_congr _ _ _ fun _ => Option.isSome_iff_ne_none

theorem positive_replay :
    0 < Pr{let z ← T}[Test z] ∧ ∃ z ∈ support T, Test z := by
  have pos : 0 < Pr{let z ← T}[Test z] := by
    rw [sampled_replay_rate b hash nonce side]
    exact ENNReal.mul_pos (positive _).ne' hitRate_pos.ne'
  exact ⟨pos,(prEvent_pos_iff _ _).mp pos⟩

end DeviceBinding.SharpVec.Honest.Example

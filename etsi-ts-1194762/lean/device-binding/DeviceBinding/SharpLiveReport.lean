-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLivePrice
import DeviceBinding.SharpHonestReplaySampled

/-! Score the public report against the actual successful response
after erasing the tracked randomness. The report program has no access
to the key scalar, the applicant's request to the issuer or its reply,
the private log, or the honest opening. The rewound proof fields are
inputs to this program, in addition to the original. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal
open Honest.Online
variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)


def answerOf (n : Option PluginNonce) (out : Option Replay.Saved) : Option Report := do
  let nonce ← n
  let packet ← out
  submit p d nonce hash packet

/-- The selected row is the only one. The tester identifies the tag
and signing exponent, as well as the unblinded holder scalar. -/
def Matches (z : Monitored Raw) : Prop :=
  ∃ (a : Entry Raw), ∃ n saved rho, z.1.log = [a] ∧ z.1.nonce = some n ∧
    z.2.1 = some saved ∧ readRecorded p d hash z.1 = some saved.1 ∧
    Delivered p d n hash x policy [a] saved ∧
    answerOf p d hash z.1.nonce z.2.1 =
      some (.credential (credential h a.input a.reply) rho)

theorem erased (z : Scored Raw d) (got : Returned p d hash x policy h z) :
    Matches p d hash x policy h z.1 := by
  obtain ⟨a,n,r,saved,log,nn,_,out,read,valid,exact⟩ := got
  refine ⟨a,n,saved,r.rho,log,nn,out,read,valid,?_⟩
  rw [nn,out]
  exact exact

variable [DecidableEq Address] (ε : ℝ≥0∞)
local notation "S" => scored p d hash cyclic x policy m pk h nonce start
local notation "Pass" => Passes p d hash x policy m pk
local notation "Ret" => Returned p d hash x policy h

local notation "M" => monitored p d hash cyclic x policy m pk h nonce start
local notation "Y" => Success p d hash x policy m pk
local notation "E" => Matches p d hash x policy h
variable (v : BLSScalar) (setup : Setup p x)
    (ok : Admissible p d policy m pk h v)
include setup ok

theorem price_without_tape (rate : PairPrice p d hash cyclic x start ε) :
    Pr{let z ← M}[Y z.1 ∧ ¬ E z] ≤ Pr{let z ← M}[Y z.1] * ε := by
  simp only [monitored,prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_)
    (price p d hash cyclic x policy m pk h nonce start ε v setup ok rate)
  exact fun z bad => ⟨bad.1,mt (erased p d hash x policy h z) bad.2⟩

theorem online_price (rate : PairPrice p d hash cyclic x start ε) :
    let user := replayClient p policy d hash cyclic m pk h nonce start
    let game := challenge p x policy user
    Pr{let z ← game}[Y (attachReplay z).1 ∧ ¬ E (attachReplay z)] ≤
      Pr{let z ← game}[Y (attachReplay z).1] * ε := by
  have bound := price_without_tape p d hash cyclic x policy m pk h nonce start ε v setup ok rate
  rw [← replay_law,prEvent_map,prEvent_map] at bound
  exact bound

end DeviceBinding.SharpDate.Keyed.Live

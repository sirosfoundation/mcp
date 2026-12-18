-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrefixContract
import DeviceBinding.SharpPrefixRepeat

/-! A tested two-call prefix for one occupied cell. The real verifier
comparison includes both earlier replies. The recovery experiment
uses its own prover, including the fallback if signing was refused. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace Lookups

variable [DecidableEq Address]

namespace Twice
variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
local notation "R" => PairTest.registration b
local notation "Regs" => (fun _ : Unit => PairTest.registration b)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "X" => PairTest.first b
local notation "Y" => PairTest.second b
local notation "F" => Warm.rules hash
local notation "L" => path b hash old
local notation "O" => IssuerRow.read b hash old
local notation "Q" => read L
local notation "Run" => AfterKey.runs Draw Regs
local notation "Paid" => AfterKey.realView Draw Regs
local notation "Sim" => AfterKey.publicView Draw Regs
local notation "D" => tv (Paid Q F X) (Sim Q F)

variable (t : Tape Fixture.request) (fallback : Packet)

def prover (p : Parameters) (st : State) (n : Replay.Nonce32) :=
  Branch.prover b hash t fallback p st.2 n

theorem installed (limit : Option ℕ) :
    Contract Draw Regs F X Y L (prover b hash t fallback) 2 1 3 limit ∧
    Sample.Setup.aliasMass (install F (client L X) (prover b hash t fallback)) Draw Regs
      3 limit = 0 ∧
    (∀ i, Run Q F i = duplicate <$> Run O F i) ∧
    D = tv (Paid O F X) (Sim O F) ∧ 0 < D ∧ D ≤ NonceContact.fee32 1 := by
  obtain ⟨hit,upper,_⟩ := positive b hash old
  obtain ⟨left,right⟩ := Example.covered b hash
  exact ⟨contract Draw Regs F X Y L (prover b hash t fallback) 2 1 3 limit
    (fun p => (length b hash old p).le) (fun p => (distinct b hash old p).le)
    (fun _ p hp st n => (Branch.budgets b hash t fallback).phase p hp st.2 n) left right,
    PairTest.alias_zero _ Draw (fun _ => b) 3 limit,
    same_run b hash old,price b hash old,hit,upper⟩

end Twice

end Lookups

end DeviceBinding.SharpDate.Profile

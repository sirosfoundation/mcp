-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrefixCharge
import DeviceBinding.SharpReplayNamedReads
import DeviceBinding.SharpPrefixTwice

/-! Three different logical addresses for one old packet and two
reads at the same old DATE address both give one prior nonce charge.
The queries are real. No earlier packet needs to have been accepted. -/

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

namespace Named
variable (history : History)

variable {Raw I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw)

variable (prover : Parameters → State → Replay.Nonce32 → Replay.Prover)
    (q q₂ : ℕ) (limit : Option ℕ)
local notation "L" => path r history

theorem billed (b : ℕ) (bound : ∀ p, (L p).length ≤ q)
    (count : ∀ p, (nonces history p).card ≤ b)
    (phase : ∀ u p, (reg u).Installed p → ∀ st n,
      IsQueryBoundP (prover p st n) (fun a => a.isRight = true) q₂)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i) :
    Scored draw reg r i L prover q₂ limit b :=
  by_nonces draw reg r i L prover q q₂ limit bound phase ok b (cover r history b count)
end Named

namespace Trio
variable (old : Replay.Nonce32) (P : Parameters → Packet)

variable {Raw I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw)

variable (prover : Parameters → State → Replay.Nonce32 → Replay.Prover)
    (q q₂ : ℕ) (limit : Option ℕ)
local notation "L" => path r old P

theorem installed (phase : ∀ u p, (reg u).Installed p → ∀ st n,
      IsQueryBoundP (prover p st n) (fun a => a.isRight = true) q₂)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
    (other : admitted reg (Prefix.scope r (fun _ => none)) j) :
    Contract draw reg r i j L prover 3 3 q₂ limit ∧
    Scored draw reg r i L prover q₂ limit 1 ∧
    ∀ p, (L p).length = 3 ∧ (L p).toFinset.card = 3 :=
  ⟨contract draw reg r i j L prover 3 3 q₂ limit (fun _ => le_rfl)
    (fun p => (distinct r old P p).le) phase ok other,
    by_nonces draw reg r i L prover 3 q₂ limit (fun _ => le_rfl) phase ok 1 (cover r old P),
    fun p => ⟨length r old P p,distinct r old P p⟩⟩
end Trio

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

theorem scored_once (t : Tape Fixture.request) (fallback : Packet) (limit : Option ℕ) :
    Contract Draw Regs F X Y L (prover b hash t fallback) 2 1 3 limit ∧
    Scored Draw Regs F X L (prover b hash t fallback) 3 limit 1 ∧
    Sample.Setup.aliasMass (install F (client L X) (prover b hash t fallback)) Draw Regs
      3 limit = 0 := by
  obtain ⟨base,raw,_⟩ := installed b hash old t fallback limit
  exact ⟨base,by_nonces Draw Regs F X L (prover b hash t fallback) 2 3 limit
    (fun _ => le_rfl)
    (fun _ p hp st n => (Branch.budgets b hash t fallback).phase p hp st.2 n)
    (Example.covered b hash).1 1 (cover b hash old),raw⟩
end Twice

end Lookups

end DeviceBinding.SharpDate.Profile

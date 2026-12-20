-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrefixEnrollment

/-! An arbitrary admitted input under the sampled installation. Match
the signing client on its complete prefix without presuming that the
client must use the honest continuation. -/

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

variable {Raw I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) (path : ListAt)
local notation "Init" => Prefix.scope r (fun _ => none)
local notation "Real" => AfterKey.realView draw reg (read path) r i
local notation "Sim" => AfterKey.publicView draw reg (read path) r
local notation "Runs" => AfterKey.runs draw reg (read path) r i
local notation "Prep" => prepare path

local notation "C" => client path i

variable (prover : Parameters → State → Replay.Nonce32 → Replay.Prover)
    (q m q₂ : ℕ) (bound : ∀ p, (path p).length ≤ q)
    (phase : ∀ u p, (reg u).Installed p → ∀ st n,
      IsQueryBoundP (prover p st n) (fun a => a.isRight = true) q₂)

include bound phase
omit [DecidableEq Address] in
theorem budgets (u : I) :
    Sample.Budgets (reg u) (install r C prover) q q₂ 1 :=
  ⟨fun _ _ => Replay.nonce_inj,fun p _ => (limits i path p).1.mono (bound p),
    phase u,fun p _ => (limits i path p).2.1⟩

theorem application (size : ∀ p, (path p).toFinset.card ≤ m)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
    (other : admitted reg (Prefix.scope r (fun _ => none)) j) (limit : Option ℕ) :
    AfterKey.Guarantees draw reg (read path) r i j m C prover q q₂ 1 limit ∧
    (project <$> Runs =ᵈ enroll draw reg i path) ∧
    (∀ p, IsQueryBoundP (C p) (fun _ => True) (q+1)) :=
  ⟨combine draw reg r i j path q m bound size ok other C prover q q₂ 1 limit
      (budgets reg r i path prover q q₂ bound phase),
    prefix_law draw reg r i path ok,fun p => (limits i path p).2.2.mono
      (Nat.add_le_add_right (bound p) 1)⟩

end Lookups

end DeviceBinding.SharpDate.Profile

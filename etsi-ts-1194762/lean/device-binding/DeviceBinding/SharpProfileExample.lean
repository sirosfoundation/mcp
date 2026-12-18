-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfilePrefixContract
import DeviceBinding.SharpHonestPairEncoding
import DeviceBinding.SharpHonestWarmSample
import DeviceBinding.SharpReplayRowPositive

/-! Use the previous DATE cell itself, including its uniform reply. The
holder choices are different and both encounter positive contact under
the public prefix law. Related test generators establish compatibility
only; all four provider advantages remain in the statement. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Example

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
    [DecidableEq Address]
local notation "R" => PairTest.registration b
local notation "Regs" => (fun _ : Unit => PairTest.registration b)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "X" => PairTest.first b
local notation "Y" => PairTest.second b
local notation "F" => Warm.rules hash
local notation "Q" => Row.cell b hash old
local notation "Read" => (StateT.run (roStep Q) (fun _ => none) : ProbComp (FieldWord × Table))
local notation "S" => Prefix.scope F (fun _ => none)
local notation "Paid" => Prefix.realView Draw Regs F
local notation "Sim" => Prefix.publicView Draw Regs F Read
local notation "D" => tv (Paid X Read) Sim

theorem size : ∀ a ∈ support Read, CacheSize a.2 1 := by
  intro a ha
  rw [Warm.fresh,mem_support_bind_iff] at ha
  obtain ⟨word,_,got⟩ := ha
  rw [support_pure,Set.mem_singleton_iff] at got
  subst a
  exact Row.size b hash old word

omit [DecidableEq Address] in
theorem covered : admitted Regs S X ∧ admitted Regs S Y :=
  ⟨fun _ p hp => ⟨1,(PairTest.both b p hp).1⟩,
   fun _ p hp => ⟨2,(PairTest.both b p hp).2⟩⟩

theorem positive :
    0 < Pr{let z ← Prefix.runs Draw Regs F X Read}[Prefix.contact F X z] := by
  have h := (Row.live_positive b hash old 0).1
  obtain ⟨z,hz,hit⟩ := (prEvent_pos_iff _ _).mp h
  let a := ((0 : FieldWord),Row.initial b hash old 0)
  refine (prEvent_pos_iff _ _).mpr ⟨(a,R,z),?_,hit⟩
  rw [Prefix.runs,Prefix.afterRead,mem_support_bind_iff]
  refine ⟨a,Row.reachable b hash old 0,?_⟩
  rw [support_map]
  refine ⟨(R,z),?_,rfl⟩
  rw [live,Sample.Setup.joint,pure_bind,support_map]
  exact ⟨z,hz,rfl⟩

theorem contact_price :
    0 < D ∧ D ≤ NonceContact.fee32 1 ∧ D = tv (Paid Y Read) Sim := by
  let cov := covered b hash
  have first := Prefix.show_law Draw Regs F X Read 1 (size b hash old) cov.1
  let : MeasurableSpace ((FieldWord × Table) × Registration ℕ × Profile.Visible) := ⊤
  exact ⟨lt_of_lt_of_eq (positive b hash old) first.simulation.symm,first.upper,
    measureETVDist_congr (Prefix.same Draw Regs F X Y Read cov.1 cov.2) EvalDistEq.rfl⟩

variable (t : Tape Fixture.request) (fallback : Packet) (limit : Option ℕ)
local notation "Req" => Warm.ask b hash old
local notation "Wallet" => Branch.prover b hash t fallback
local notation "V" => Warm.strategy b hash old t fallback

/-- This application of the general theorem charges the one pre-nonce
DATE read to the security client. It also exposes the reply on both
sides of the honest comparison. The security client may output its
fallback on a signing refusal. The honest wallets stop instead. -/
theorem installed :
    Prefix.Guarantees Draw Regs F X Y Read 1 Req Wallet 1 3 1 limit ∧
    Sample.Setup.aliasMass V Draw Regs 3 limit = 0 ∧
    Pr{let z ← (R).beginRun Req}[z.2.1 = none] = Honest.fee ∧
    (∀ p, IsQueryBoundP (Req p) (fun _ => True) 2) ∧
    0 < D ∧ D ≤ NonceContact.fee32 1 ∧ D = tv (Paid Y Read) Sim := by
  have both := covered b hash
  refine ⟨Prefix.combine Draw Regs F X Y Read 1 (size b hash old) both.1 both.2
    Req Wallet 1 3 1 limit (fun _ => Warm.budgets b hash old t fallback),
    PairTest.alias_zero V Draw (fun _ => b) 3 limit,
    Warm.sampled_refusal b hash old,fun p => (Warm.limits b hash old p).2.2,
    contact_price b hash old⟩

end Example

end DeviceBinding.SharpDate.Profile

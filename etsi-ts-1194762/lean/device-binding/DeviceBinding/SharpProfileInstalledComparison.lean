-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileInstalledRow
import DeviceBinding.SharpProfileAfterMean
import DeviceBinding.SharpReplayIssuerPositive

/-! Price the actual earlier DATE lookup without conditioning on a
particular installation, nonce or release. The contact price is for
the suppressing simulator. The bounded simulator uses a separate law. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace InstalledRow

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32) [DecidableEq Address]
local notation "R" => PairTest.registration b
local notation "Regs" => (fun _ : Unit => PairTest.registration b)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "X" => PairTest.first b
local notation "Y" => PairTest.second b
local notation "F" => Warm.rules hash
local notation "Read" => IssuerRow.read b hash old
local notation "Prep" => IssuerRow.prepare b hash old
local notation "Init" => Prefix.scope F (fun _ => none)
local notation "Paid" => AfterKey.realView Draw Regs Read F
local notation "Sim" => AfterKey.publicView Draw Regs Read F
local notation "W" => AfterKey.runs Draw Regs Read F
local notation "D" => tv (Paid X) Sim
local notation "A" => (1 - Honest.fee)^3
local notation "π" => Replay.HonestRun.hitRate
local notation "Req" => IssuerRead.ask b hash old

theorem price :
    D = average ($ᵗ FieldWord) (fun u =>
      Pr{let z ← Capped.play Draw Regs (IssuerRow.scope b hash old u) X}[
        touched (IssuerRow.scope b hash old u) X z]) := by
  exact AfterKey.price Draw Regs Read ($ᵗ FieldWord) Prep F X
    (IssuerRow.read_law b hash old) (Example.covered b hash).1

theorem charges :
    0 < D ∧ D ≤ NonceContact.fee32 1 ∧ D = tv (Paid Y) Sim := by
  obtain ⟨left,right⟩ := Example.covered b hash
  have rep := IssuerRow.read_law b hash old
  have eq := AfterKey.same Draw Regs Read ($ᵗ FieldWord) Prep F X Y rep left right
  let : MeasurableSpace ((FieldWord × Table) × Registration ℕ × Profile.Visible) := ⊤
  exact ⟨lt_of_lt_of_eq (IssuerRow.average_positive b hash old) (price b hash old).symm,
    AfterKey.cache Draw Regs Read ($ᵗ FieldWord) Prep F X rep left (size b hash old),
    measureETVDist_congr eq EvalDistEq.rfl⟩

noncomputable def recovered (i : Inputs ℕ) :=
  Pr{let z ← W i}[Prefix.accepts F i z ∧ framed (Prefix.scope F z.1.2) i z.2]

theorem holders :
    (Paid X =ᵈ Paid Y) ∧
    0 < D ∧ D ≤ NonceContact.fee32 1 ∧
    recovered b hash old X = (A - D) * π ∧
    recovered b hash old Y = (A - D) * π ∧
    0 < (A - D) * π ∧
    ∀ i, i = X ∨ i = Y → ∀ t,
      tv (IssuerRow.embed <$> Paid i) (IssuerRow.simulated b hash old t) ≤ Row.nonceFee t := by
  obtain ⟨hit,upper,agree⟩ := charges b hash old
  obtain ⟨left,right⟩ := Example.covered b hash
  have rep := IssuerRow.read_law b hash old
  have ret := fun i h => (AfterKey.one_show Draw Regs Read ($ᵗ FieldWord) Prep F i 1
    rep (size b hash old) h).framed_return
  refine ⟨AfterKey.same Draw Regs Read ($ᵗ FieldWord) Prep F X Y rep left right,
    hit,upper,ret X left,?_,ENNReal.mul_pos
      (tsub_pos_of_lt (lt_of_le_of_lt upper Example.prior_below_acceptance)).ne'
      Replay.HonestRun.hitRate_pos.ne',bounded b hash old⟩
  rw [agree]
  exact ret Y right

end InstalledRow

end DeviceBinding.SharpDate.Profile

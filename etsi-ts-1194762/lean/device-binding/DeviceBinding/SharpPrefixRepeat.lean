-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpReplayReadTwice
import DeviceBinding.SharpProfileInstalledComparison
import DeviceBinding.SharpPrefixSimulation
import DeviceBinding.SharpPrefixMatch

/-! Repeat the real DATE read at the installed issuer. The second
reply stays in the observed history. No extra cell is occupied and
the entire ensuing honest experiment is unchanged. -/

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

def duplicate {A : Type} (z : (FieldWord × Table) × A) :
    (List FieldWord × Table) × A := (([z.1.1,z.1.1],z.1.2),z.2)

theorem twice_law {Raw I Z : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (f : Registration Raw → BLSScalarˣ → Table → ProbComp Z) :
    AfterKey.after draw reg Q f = duplicate <$> AfterKey.after draw reg O f := by
  simp only [AfterKey.after,read_eq,map_bind,bind_map_left,Functor.map_map]
  rfl

theorem same_run (i : Inputs ℕ) :
    Run Q F i = duplicate <$> Run O F i :=
  twice_law b hash old Draw Regs _

theorem price :
    D = tv (Paid O F X) (Sim O F) := by
  have ok := (Example.covered b hash).1
  have h := Lookups.one_show Draw Regs F X L 2 1 (fun _ => le_rfl)
    (fun p => (distinct b hash old p).le) ok
  have s := AfterKey.exact_loss Draw Regs O ($ᵗ FieldWord) (IssuerRow.prepare b hash old)
    F X (IssuerRow.read_law b hash old) ok
  rw [h.simulation,s,same_run,prEvent_map]
  rfl

theorem positive :
    0 < D ∧ D ≤ NonceContact.fee32 1 ∧
    ∀ k, tv (Privacy.ReadList.embed <$> Paid Q F X)
      (simulate Draw Regs F L (fun _ => none) (8*k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹ := by
  have h := InstalledRow.charges b hash old
  refine ⟨(price b hash old).symm ▸ h.1,(price b hash old).symm ▸ h.2.1,fun k => ?_⟩
  exact bounded Draw Regs F X L 2 1 (fun _ => le_rfl) (fun p => (distinct b hash old p).le)
    (Example.covered b hash).1 k

end Twice

end Lookups

end DeviceBinding.SharpDate.Profile

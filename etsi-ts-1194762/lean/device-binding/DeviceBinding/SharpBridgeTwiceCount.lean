-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeWitness
import DeviceBinding.SharpBridgeBitLaw
import DeviceBinding.SharpBridgeOneTail

/-! The upper tail bound is attained with two previous lookups at one DATE
address. The two real holders still have the same complete counted view.
The positive tail concerns the uncapped extraction, not the live prover. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open Rewinding
section
variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Exp" => Sample.Recorded.reference Draw Regs V
variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
variable (limit : Option ℕ)
local notation "Fee" => publicCost (wordsAt limit) r.hash
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 limit

local notation "View" => view R r i dummy path
local notation "Hit" => Sample.Recorded.hits Draw Regs V
local notation "Read" => Profile.Lookups.read path
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Read r

include ok
theorem one_trial_tail (size : ∀ params, R.Installed params → (path params).toFinset.card ≤ 1) :
    Pr{let z ← Sample.Setup.trial Draw Regs V 3 none}[4 < z.2.2] =
      Hit / Fintype.card FieldWord := by
  rw [← (Sample.Recorded.trial_law Draw Regs V 3 none).prEvent_eq,prEvent_map]
  exact (over_four R r i dummy path ok).1.trans (one_tail R r i dummy path ok size)
end


variable [DecidableEq Address] (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
local notation "R" => PairTest.registration b
local notation "Regs" => (fun _ : Unit => PairTest.registration b)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "X" => PairTest.first b
local notation "Y" => PairTest.second b
local notation "F" => Warm.rules hash
local notation "L" => Profile.Lookups.Twice.path b hash old
local notation "Q" => Profile.Lookups.read L
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Q F
local notation "D" => tv (view R F X blank L) Sim
local notation "A" => (1 - Honest.fee)^3
local notation "Trial" => (fun i => Sample.Setup.trial Draw Regs (strategy R F i blank L) 3 none)
local notation "N" => (Fintype.card FieldWord : ℝ≥0∞)
local notation "Count" => (fun i => withCount R F i blank L)

theorem twice_counter (i : Inputs ℕ) (which : i = X ∨ i = Y) :
    Pr{let z ← Trial i}[4 < z.2.2] = D / N ∧ expRuns (Prod.snd <$> Trial i) ≤ 4 := by
  have ok : Profile.admitted Regs (Profile.Prefix.scope F (fun _ => none)) i := by
    rcases which with rfl | rfl
    · exact (Profile.Example.covered b hash).1
    · exact (Profile.Example.covered b hash).2
  refine ⟨?_,(trial_mean R F i blank L ok).2⟩
  rw [one_trial_tail R F i blank L ok
    (fun p _ => (Profile.Lookups.Twice.distinct b hash old p).le),
    (twice_row b hash old none i which).contact]

theorem twice_sharp (limit : Option ℕ) :
    (Count X limit =ᵈ Count Y limit) ∧
    Pr{let z ← Trial X}[4 < z.2.2] = D / N ∧
    Pr{let z ← Trial Y}[4 < z.2.2] = D / N ∧
    0 < D / N ∧ D / N ≤ NonceContact.fee32 1 / N := by
  obtain ⟨a,b'⟩ := Profile.Example.covered b hash
  obtain ⟨_,_,_,pos,upper⟩ := two_holders b hash old limit
  exact ⟨equal_counts R F X blank L a limit 2 (fun _ => le_rfl) Y blank b',
    (twice_counter b hash old X (.inl rfl)).1,(twice_counter b hash old Y (.inr rfl)).1,
    ENNReal.div_pos pos.ne' (by simp),by rw [div_eq_mul_inv,div_eq_mul_inv]; exact mul_le_mul_left upper _⟩

end DeviceBinding.SharpDate.Bridge

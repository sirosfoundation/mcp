-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveDistance
import DeviceBinding.SharpPrivacyTight
import DeviceBinding.SharpPrivacyPair

/-! Functional checks on the two-holder setup and on a single prior
DATE address. The generators here are deliberately related. Failure
of a replay is scored on the same live run as the presentation. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal
open Honest.Online Privacy Privacy.Sampled

namespace Application

variable (b : Fixture.Basis) (hash : Digest) (nonce : Parameters → ProbComp PluginNonce)
variable [DecidableEq Address]
local notation "R" => PairTest.registration b
local notation "S" => PairTest.common hash nonce (fun _ _ => none)
local notation "π" => Replay.HonestRun.hitRate
local notation "a" => (1 - Honest.fee)^3

noncomputable def recovered {Raw : Type} (s : Scope) (reg : Registration Raw) (i : Inputs Raw) :
    ℝ≥0∞ :=
  let v := plan s i
  Pr{let z ← reg.sampled (reg.replayHolder v)}[AcceptedRun reg v z ∧ ReturnedRun reg v z]

theorem two_holders :
    recovered S R (PairTest.first b) = a * π ∧
    recovered S R (PairTest.second b) = a * π ∧ 0 < a * π ∧
    observation S R (PairTest.first b) =ᵈ observation S R (PairTest.second b) ∧
    observation S R (PairTest.first b) =ᵈ keySimulated S R ∧
    observation S R (PairTest.second b) =ᵈ keySimulated S R := by
  have cov := PairTest.covered b hash nonce (fun _ _ => none)
  have lh := from_empty S R (PairTest.first b) (fun p hp => (cov p hp).1) (fun _ _ => rfl)
  have rh := from_empty S R (PairTest.second b) (fun p hp => (cov p hp).2) (fun _ _ => rfl)
  exact ⟨lh.1.trans (congrArg (fun x => a * x) Replay.HonestRun.cube.symm),
    rh.1.trans (congrArg (fun x => a * x) Replay.HonestRun.cube.symm),
    ENNReal.mul_pos PairTest.positive.ne' Replay.HonestRun.hitRate_pos.ne',
    lh.2.2.trans rh.2.2.symm,lh.2.2,rh.2.2⟩

variable (scope : ScalarPluginContext) (n : PluginNonce)
    (c u v : BlsG1) (word : FieldWord)
local notation "F" => OneDigit.fixed scope n hash c u v word
local notation "I" => PairTest.first b

theorem single_prior (nz : c ≠ 0) :
    Pr{let z ← (R).sampled ((R).replayHolder (plan F I))}[AcceptedRun R (plan F I) z] = a ∧
    recovered F R I = (a - (1 - Honest.fee)^2 / (blsOrder : ℝ≥0∞)^3) * π := by
  have cov : ∀ p, (R).Installed p → good F R I p := by
    intro p hp
    have old := (PairTest.both b p hp).1
    exact ⟨1,old.admits,old.encode,old.holder,old.point,old.numerator,old.lower,
      (by decide : (1 : BLSScalar).val ≤ 1)⟩
  refine ⟨(R).sampled_replay_exact _ cov,?_⟩
  unfold recovered
  dsimp only
  rw [recovered_mass F R I cov,OneDigit.fixture_distance scope n hash c u v word b nz]

end Application

end DeviceBinding.SharpDate.Keyed.Live

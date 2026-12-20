-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSampleLaw

/-! Each score belongs to the output of one program set before drawing
the issuer key. The four programs use only the public registration and
their signing interface. No claim is made about the underlying assumptions. -/

namespace DeviceBinding.SharpDate.Keyed.Sample
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest.Online OracleComp OracleSpec ENNReal

variable {Msg St N : Type}

variable (R : Registration Msg) (A : ClientFor Msg)

def won (z : Answer Msg) : Prop :=
  Wins (R.parameters z.1) z.1 z.2.2 z.2.1

noncomputable def combinedAdv : ℝ≥0∞ :=
  Pr{let z ← R.sampled A}[won R z]

noncomputable def keyScore : ℝ≥0∞ :=
  Pr{let z ← R.sampled (projectClient A keyOut)}[KeyWin (R.parameters z.1) z.2.1]

noncomputable def zeroScore : ℝ≥0∞ :=
  Pr{let z ← R.sampled (projectClient A zeroOut)}[ZeroWin (R.parameters z.1) z.2.1]

noncomputable def relationScore : ℝ≥0∞ :=
  Pr{let z ← R.sampled (projectClient A relationOut)}[RelationWin (R.parameters z.1) z.2.1]

noncomputable def authScore : ℝ≥0∞ :=
  Pr{let z ← R.sampled (projectClient A authOut)}[AuthWin (R.parameters z.1) z.1 z.2.1 z.2.2]

theorem combined_eq :
    combinedAdv R A =
      keyScore R A + (zeroScore R A + (relationScore R A + authScore R A)) := by
  simp only [combinedAdv,keyScore,zeroScore,relationScore,authScore,Registration.sampled,
    prEvent_bind_eq_sum_fintype,prEvent_map,← Finset.sum_add_distrib,← mul_add]
  apply Finset.sum_congr rfl
  intro k _
  have split := advantage_eq (R.parameters k) k (R.policy (R.parameters k)) A
  refine congrArg (HMul.hMul _) ?_
  exact split

end DeviceBinding.SharpDate.Keyed.Sample

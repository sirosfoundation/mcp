-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpSampleFrame
import DeviceBinding.SharpSampleProvider

/-! A provider may sample the bases and public registration before key
generation. The installation index stays with the challenger. Each
program receives just the resulting Parameters and the signing service.
No distribution on bases is asserted secure. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Sample.Setup
open Honest.Online OracleComp OracleSpec ENNReal

variable {I Msg St N : Type} (draw : ProbComp I) (reg : I → Registration Msg)

noncomputable def joint {B : Type} (f : Registration Msg → ProbComp B) :
    ProbComp (Registration Msg × B) := do
  let i ← draw
  Prod.mk (reg i) <$> f (reg i)

noncomputable def game {B : Type} (client : Parameters → OracleComp (SignerSpec Msg) B) :=
  joint draw reg fun R => R.sampled client

variable (A : ClientFor Msg)
noncomputable def keyAdv : ℝ≥0∞ :=
  Pr{let z ← game draw reg (projectClient A keyOut)}[
    KeyWin (z.1.parameters z.2.1) z.2.2.1]

noncomputable def zeroAdv : ℝ≥0∞ :=
  Pr{let z ← game draw reg (projectClient A zeroOut)}[
    ZeroWin (z.1.parameters z.2.1) z.2.2.1]

noncomputable def relationAdv : ℝ≥0∞ :=
  Pr{let z ← game draw reg (projectClient A relationOut)}[
    RelationWin (z.1.parameters z.2.1) z.2.2.1]

noncomputable def authAdv : ℝ≥0∞ :=
  Pr{let z ← game draw reg (projectClient A authOut)}[
    AuthWin (z.1.parameters z.2.1) z.2.1 z.2.2.1 z.2.2.2]

noncomputable def charge : ℝ≥0∞ :=
  keyAdv draw reg A + (zeroAdv draw reg A + (relationAdv draw reg A + authAdv draw reg A))

theorem scores :
    Pr{let z ← game draw reg A}[won z.1 z.2] = charge draw reg A := by
  simp only [charge,keyAdv,zeroAdv,relationAdv,authAdv,game,joint,
    prEvent_bind_eq_tsum,prEvent_map,← tsum_add,← mul_add]
  exact tsum_congr fun i => congrArg (HMul.hMul _) (combined_eq (reg i) A)

local notation "F" => projectClient A authOut

noncomputable def pointAdv : ℝ≥0∞ :=
  Pr{let z ← game draw reg (pointClient F unchanged)}[
    PointWin (z.1.parameters z.2.1) z.2.1 z.2.2]

noncomputable def collisionAdv : ℝ≥0∞ :=
  Pr{let z ← game draw reg F}[
    CollisionWin (z.1.parameters z.2.1) z.2.1 unchanged z.2.2]

theorem pair_score :
    authAdv draw reg A = pointAdv draw reg A + collisionAdv draw reg A := by
  simp only [authAdv,pointAdv,collisionAdv,game,joint,prEvent_bind_eq_tsum,prEvent_map,
    ← tsum_add,← mul_add]
  exact tsum_congr fun i => congrArg (HMul.hMul _) (point_score (reg i) A)

end Sample.Setup
end DeviceBinding.SharpDate.Keyed

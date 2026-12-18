-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonReplayFacts
import DeviceBinding.SharpHonestCommonSampled
import DeviceBinding.SharpHonestCommonRelease

/-! The keyed decision uses the actual retained wallet output. Its
acceptance does not require the audit to return compatible siblings. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) [DecidableEq Address]
local notation "E" => (fun _ : Address => (none : Option FieldWord))
local notation "R" => audited p d n hash cyclic w

variable (x : BLSScalar) (ready : Ready p d w x)
include ready

theorem audited_passed_iff {z} (hz : z ∈ support R) :
    Passed (Privacy.scored p d n hash x z.1) ↔ z.2.1.isSome = true := by
  have observed : z.1 ∈ support (Privacy.withFront p d n hash cyclic w E) := by
    rw [← support_eq_of_evalDistEq (audited_project p d n hash cyclic w),support_map]
    exact ⟨z,hz,rfl⟩
  rw [Privacy.score_release p d n hash cyclic w x E ready observed]
  have released : Passed (Privacy.reported z.1) ↔ z.1.2.1 ≠ none := by
    cases h : z.1.2.1 <;> simp [Passed,Privacy.reported,h]
  refine released.trans ((not_congr (audited_reads p d n hash cyclic w x ready hz).2.1).symm.trans ?_)
  cases z.2.1 <;> simp

theorem audited_passed {z} (hz : z ∈ support R) {u} (hu : z.2.1 = some u) :
    Passed (Privacy.scored p d n hash x z.1) := by
  rw [audited_passed_iff p d n hash cyclic w x ready hz,hu]
  rfl

end DeviceBinding.SharpDate.Honest.Online.Common

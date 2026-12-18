-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonReplayFacts

/-! Exact sibling-return probability after a successful issuance.
Both wallet guard failures stay in the denominator. -/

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
local notation "P" => Replay.threeCalls p d n hash cyclic w
local notation "T" => Replay.trial p d n hash E
local notation "C" => Replay.cappedTrial p d n hash E

variable (x : BLSScalar) (ready : Ready p d w x)
include ready

theorem auditAt_rate (r : Draw d) :
    Pr{let z ← auditAt p d n hash cyclic w r}[HasSiblings z] =
      if keep p w r.t r.rho then Replay.HonestRun.hitRate else 0 := by
  by_cases go : keep p w r.t r.rho = true
  · have ok := eligible p d w x r ready go
    simp only [auditAt,ite_eq_left go,prEvent_map]
    rw [(Replay.HonestRun.four_capped p d n hash cyclic w r x ok).prEvent_eq,
      ← Replay.HonestRun.hits p d n hash cyclic w r x ok]
    refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
    constructor
    · rintro ⟨u,hu,good⟩
      have e : z.1 = u := Option.some.inj hu
      subst u
      obtain ⟨s,got⟩ := Option.ne_none_iff_exists'.mp good
      exact ⟨s,got,Replay.supported p d n hash E (P r) 3 hz got⟩
    · rintro ⟨s,got,_⟩
      exact ⟨z.1,rfl,by rw [got]; exact Option.some_ne_none s⟩
  · simp [auditAt,go,HasSiblings]

theorem audited_rate :
    Pr{let z ← audited p d n hash cyclic w}[HasSiblings z] =
      (1 - fee) ^ 2 * Replay.HonestRun.hitRate := by
  classical
  rw [audited,← guard_exact p d cyclic w ready.issued.holderBase,
    prEvent_bind_eq_tsum,prEvent_eq_tsum_ite (draws d) (fun r => keep p w r.t r.rho = true),
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun r => ?_
  rw [auditAt_rate p d n hash cyclic w x ready r]
  split <;> simp

end DeviceBinding.SharpDate.Honest.Online.Common

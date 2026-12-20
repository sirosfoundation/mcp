-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonReplay

/-! A selected wallet run from a given logical cache. Both ordinary
and audited observations retain the same prior replies. The guard
abort keeps the front and returns the initial table unchanged. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) [DecidableEq Address] (initial : Table)
local notation "E" => (fun _ : Address => (none : Option FieldWord))
local notation "P" => Replay.threeCalls p d n hash cyclic w
local notation "T" => Replay.trial p d n hash initial
local notation "C" => Replay.cappedTrial p d n hash initial


noncomputable def auditAt (r : Draw d) : ProbComp Audited :=
  let f := front p d n hash (walletPoints p n w r.t r.rho)
  if keep p w r.t r.rho then
    (fun z => ((f,restore p d n hash initial z.1.1),some z.1,z.2)) <$> C (P r) 3 3
  else pure ((f,none,initial),none,0)

noncomputable def audited : ProbComp Audited :=
  draws d >>= auditAt p d n hash cyclic w initial

theorem audited_project :
    Prod.fst <$> audited p d n hash cyclic w initial =ᵈ Privacy.withFront p d n hash cyclic w initial := by
  rw [audited,Privacy.withFront,map_bind]
  refine EvalDistEq.bind_right _ (fun r => ?_)
  let f := front p d n hash (walletPoints p n w r.t r.rho)
  by_cases go : keep p w r.t r.rho = true
  · have law := Replay.capped_original p d n hash initial (P r) 3 3
      (Replay.three_budget p d n hash cyclic w r)
    rw [read_original p d n hash cyclic w r initial go,← map_eq_pure_bind]
    simp only [auditAt,ite_eq_left go,Functor.map_map]
    have projected := law.map (fun o => (f,restore p d n hash initial o))
    rw [Functor.map_map] at projected
    exact projected
  · simp only [auditAt,readPacket,ite_eq_right go,map_pure,pure_bind]
    exact EvalDistEq.rfl

omit initial in
theorem auditAt_empty (r : Draw d) :
    auditAt p d n hash cyclic w E r = Common.auditAt p d n hash cyclic w r := rfl

omit initial in
theorem audited_empty :
    audited p d n hash cyclic w E = Common.audited p d n hash cyclic w := rfl

end DeviceBinding.SharpDate.Honest.Online.Common.Prior

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCommon
import DeviceBinding.SharpHonestCapture
import DeviceBinding.SharpReplayFour

/-! Replay for the selected credential in a single empty-table wallet
call. The private audit retains actual sibling output alongside the
ordinary observation. A failed guard retains the preparation and does
not start the prover or the verifier. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

abbrev Audited := Privacy.Observation × Option Replay.Saved × ℕ

def HasSiblings (z : Audited) : Prop :=
  ∃ u, z.2.1 = some u ∧ u.2 ≠ none

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) [DecidableEq Address]
local notation "E" => (fun _ : Address => (none : Option FieldWord))
local notation "P" => Replay.threeCalls p d n hash cyclic w
local notation "T" => Replay.trial p d n hash E
local notation "C" => Replay.cappedTrial p d n hash E

noncomputable def auditAt (r : Draw d) : ProbComp Audited :=
  let f := front p d n hash (walletPoints p n w r.t r.rho)
  if keep p w r.t r.rho then
    (fun z => ((f,restore p d n hash E z.1.1),some z.1,z.2)) <$> C (P r) 3 3
  else pure ((f,none,E),none,0)

noncomputable def audited : ProbComp Audited :=
  draws d >>= auditAt p d n hash cyclic w

theorem audited_project :
    Prod.fst <$> audited p d n hash cyclic w =ᵈ Privacy.withFront p d n hash cyclic w E := by
  rw [audited,Privacy.withFront,map_bind]
  refine EvalDistEq.bind_right _ (fun r => ?_)
  let f := front p d n hash (walletPoints p n w r.t r.rho)
  by_cases go : keep p w r.t r.rho = true
  · have law := Replay.capped_original p d n hash E (P r) 3 3
      (Replay.three_budget p d n hash cyclic w r)
    rw [read_original p d n hash cyclic w r E go,← map_eq_pure_bind]
    simp only [auditAt,ite_eq_left go,Functor.map_map]
    have projected := law.map (fun o => (f,restore p d n hash E o))
    rw [Functor.map_map] at projected
    exact projected
  · simp only [auditAt,readPacket,ite_eq_right go,map_pure,pure_bind]
    exact EvalDistEq.rfl

end DeviceBinding.SharpDate.Honest.Online.Common

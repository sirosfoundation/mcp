-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayObserved

/-! A single eligible vector presentation with any prior table. The
capped run's packet, original replies, charge and return bit have a
public conditional law preserving dependence on the three replies. -/

namespace DeviceBinding.SharpVec.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
open Replay.HonestRun
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Honest.Draw p) [DecidableEq (Address L N D)]
    (prior : Honest.Table L N D)

local notation "P" => Replay.threeCalls p n hash cyclic w r
local notation "V" => Replay.setting p n hash
local notation "Q" => Honest.queries p n hash cyclic w r
local notation "B" => simulateQ (cacheFirst prior) (Replay.augmented p n hash P)
local notation "tab" => fixedTape.eagerTable (posRun V B 6)
local notation "old" => prior ∘ Q
local notation "G" => generated p n hash cyclic w r prior
local notation "U" => Replay.cappedTrial p n hash prior P 3 3
local notation "O" => Replay.original p n hash prior P

variable (x : BLSScalar) (ready : Honest.Ready p w x)
   (go : Honest.keep p w r.t r.rho = true)
include ready go

theorem marked_law :
    (fun z => (z.1.1,z.2,z.1.2.isSome)) <$> U =ᵈ (G >>= tallyAt (old)) := by
  refine ((Replay.capped_law p n hash prior P 3 3).map _).trans ?_
  rw [Replay.trial,Functor.map_map,Functor.map_map]
  change clipped <$> Replay.full p n hash prior P 3 =ᵈ _
  refine ((ResetPolicy.attempt_eagerTable fixedTape (posRun V B 6)
    (Trace.algorithm V Replay.slots 6)).map clipped).trans ?_
  rw [map_bind]
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_const tab _)
  exact OracleComp.EvalDistEq.bind_congr_of_support _ fun _ hF =>
    table_law p n hash cyclic w r prior x ready go hF

theorem generated_law : O =ᵈ G := by
  refine (Replay.capped_original p n hash prior P 3 3
    (Replay.three_budget p n hash cyclic w r)).symm.trans ?_
  have h := (marked_law p n hash cyclic w r prior x ready go).map Prod.fst
  rw [Functor.map_map,map_bind] at h
  refine h.trans ?_
  have same : (G >>= pure) =ᵈ G := by rw [bind_pure]
  refine EvalDistEq.trans ?_ same
  refine EvalDistEq.bind_right _ fun o => ?_
  simp only [tallyAt,map_bind,map_pure]
  refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
  exact OracleComp.EvalDistEq.bind_const _ _

theorem eligible_tally :
    (fun z => (z.1.1,z.2,z.1.2.isSome)) <$> U =ᵈ (O >>= tallyAt (old)) :=
  (marked_law p n hash cyclic w r prior x ready go).trans
    ((generated_law p n hash cyclic w r prior x ready go).symm.bind_left _)

end DeviceBinding.SharpVec.Bridge

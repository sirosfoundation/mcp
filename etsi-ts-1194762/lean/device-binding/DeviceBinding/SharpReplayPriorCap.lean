-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayFour
import DeviceBinding.SharpHonestNoContact
import DeviceBinding.SharpHonestOccupied

/-! On an eligible fixed tape, a prior read may change the cost.
Clipping to four executions preserves the entire saved return:
at an occupied address there are already no useful siblings, and
without contact the unbounded run count is exactly four. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Socket.FirstAccepting.RunLimit
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) [DecidableEq Address] (start : Table)
    (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)

local notation "P" => threeCalls p d n hash cyclic w r
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "T" => trial p d n hash start P 3
local notation "C" => cappedTrial p d n hash start P 3 3

include ready

theorem prior_clip_on {z} (hz : z ∈ support T) :
    keepOriginal 4 z = (z.1, min z.2 4) := by
  by_cases over : 4 < z.2
  · have empty : z.1.2 = none := by
      by_cases fresh : ∀ i, start (Q i) = none
      · rw [Honest.trial_fresh p d n hash cyclic w r start fresh] at hz
        exact (over.ne (four p d n hash cyclic w r x ready hz).symm).elim
      · obtain ⟨i,hit⟩ := not_forall.mp fresh
        exact Honest.occupied_none p d n hash cyclic w r start i hit hz
    rw [keepOriginal,ite_eq_left over]
    exact Prod.ext (Prod.ext rfl empty.symm) (min_eq_right over.le).symm
  · rw [keepOriginal,ite_eq_right over,min_eq_left (le_of_not_gt over)]

theorem prior_clipped :
    C =ᵈ (fun z : Saved × ℕ => (z.1, min z.2 4)) <$> T := by
  refine (capped_law p d n hash start P 3 3).trans ?_
  refine EvalDistEq.of_forall_prEvent_eq fun e => ?_
  rw [prEvent_map,prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z hz => ?_
  exact iff_of_eq (congrArg e (prior_clip_on p d n hash cyclic w r start x ready hz))

theorem prior_saved : Prod.fst <$> C =ᵈ Prod.fst <$> T := by
  have law := (prior_clipped p d n hash cyclic w r start x ready).map Prod.fst
  rw [Functor.map_map] at law
  exact law

end DeviceBinding.SharpDate.Replay.HonestRun

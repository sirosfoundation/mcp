-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeProgram
import DeviceBinding.SharpBridgeCapture

/-! The operational cutoff preserves the original even on a timeout.
The inactive count is projected to the stopped wallet's zero counter.
The final randomized-tape statement is conditional only on the indicated
uncapped replay equality, including its count and any captured siblings. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Honest.Online OracleComp OracleSpec FirstAccepting.RunLimit

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (dummy : Packet) (rnd : Honest.Draw d)
    [DecidableEq Address] (prior : Honest.Table)

local notation "C" => captureOf p d n hash prior
local notation "T" => Replay.trial p d n hash prior
local notation "U" => Replay.cappedTrial p d n hash prior
local notation "F" => fixed p d n hash cyclic w dummy
local notation "G" => Honest.keep p w rnd.t rnd.rho
local notation "P" => random p d n hash cyclic w dummy

private theorem from_capped (prover : Replay.Prover) (q t : ℕ) {z}
    (hz : z ∈ support (U prover q t)) :
    ∃ r ∈ support (T prover q), z.1.1 = r.1.1 := by
  rw [support_eq_of_evalDistEq (Replay.capped_law p d n hash prior prover q t),
    support_map] at hz
  obtain ⟨r,hr,rfl⟩ := hz
  refine ⟨r,hr,?_⟩
  unfold keepOriginal
  split <;> rfl

theorem stop_cap_capture (q t : ℕ) :
    C <$> U (pure (stop dummy)) q t =ᵈ (pure ((none,prior),none,0) : ProbComp Honest.Captured) := by
  refine EvalDistEq.trans ?_ (EvalDistEq.map_const (U (pure (stop dummy)) q t) _)
  suffices eq : C <$> U (pure (stop dummy)) q t =
      (fun _ => ((none,prior),none,0)) <$> U (pure (stop dummy)) q t by rw [eq]
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  apply OracleComp.bind_congr_of_forall_mem_support _
  intro z hz
  obtain ⟨r,hr,eq⟩ := from_capped p d n hash prior (pure (stop dummy)) q t hz
  simp [captureOf,eq,marker_packet p d n hash dummy prior q hr]

theorem fixed_cap_capture :
    C <$> U (F rnd) 3 3 =ᵈ capCapture p d hash cyclic prior n w rnd := by
  rw [capCapture]
  by_cases go : G = true
  · rw [ite_eq_left go]
    have same : C <$> U (F rnd) 3 3 = Honest.save p d n hash prior <$> U (F rnd) 3 3 := by
      rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
      apply OracleComp.bind_congr_of_forall_mem_support _
      intro z hz
      obtain ⟨r,hr,eq⟩ := from_capped p d n hash prior (F rnd) 3 3 hz
      have yes : live z.1.1.1 = true := by
        rw [eq,fixed_live p d n hash cyclic w dummy rnd prior hr,go]
      simp only [Function.comp_apply,captureOf,ite_eq_left yes]
    rw [same,fixed,ite_eq_left go]
  · rw [ite_eq_right go,fixed,ite_eq_right go]
    exact stop_cap_capture p d n hash dummy prior 3 3

theorem random_capped (law : T P 3 =ᵈ (Honest.draws d >>= fun t => T (F t) 3)) :
    U P 3 3 =ᵈ (Honest.draws d >>= fun t => U (F t) 3 3) := by
  refine (Replay.capped_law p d n hash prior P 3 3).trans ?_
  refine (law.map _).trans ?_
  rw [map_bind]
  apply EvalDistEq.bind_right
  intro t
  exact (Replay.capped_law p d n hash prior (F t) 3 3).symm

theorem random_cap_capture (law : T P 3 =ᵈ (Honest.draws d >>= fun t => T (F t) 3)) :
    C <$> U P 3 3 =ᵈ (Honest.draws d >>= fun t => capCapture p d hash cyclic prior n w t) := by
  refine ((random_capped p d n hash cyclic w dummy prior law).map C).trans ?_
  rw [map_bind]
  apply EvalDistEq.bind_right
  intro t
  exact fixed_cap_capture p d n hash cyclic w dummy t prior

end DeviceBinding.SharpDate.Bridge

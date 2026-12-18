-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeReplay
import DeviceBinding.SharpBridgeCapture
import DeviceBinding.SharpBridgeInactive
import DeviceBinding.SharpReplayPriorCap

/-! The operational cutoff preserves every saved field of the randomized
wallet at any budget of at least four complete executions. Only the count
is clipped. This does not bound the uncapped count on occupied inputs. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
open Socket.FirstAccepting.RunLimit

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    [DecidableEq Address] (prior : Honest.Table)
local notation "T" => Replay.trial p d n hash prior
local notation "U" => Replay.cappedTrial p d n hash prior

private theorem from_support (P : Replay.Prover) (q t : ℕ)
    (over : ∀ z ∈ support (T P q), t+1 < z.2 → z.1.2 = none) :
    U P q t =ᵈ (fun z : Replay.Saved × ℕ => (z.1, min z.2 (t+1))) <$> T P q := by
  refine (Replay.capped_law p d n hash prior P q t).trans ?_
  refine EvalDistEq.of_forall_prEvent_eq fun E => ?_
  rw [prEvent_map,prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z hz => ?_
  apply iff_of_eq
  apply congrArg E
  by_cases long : t+1 < z.2
  · rw [keepOriginal,ite_eq_left long]
    exact Prod.ext (Prod.ext rfl (over z hz long).symm) (min_eq_right long.le).symm
  · rw [keepOriginal,ite_eq_right long,min_eq_left (le_of_not_gt long)]

theorem stop_clipped (dummy : Packet) (q t : ℕ) :
    U (pure (stop dummy)) q t =ᵈ
      (fun z : Replay.Saved × ℕ => (z.1, min z.2 (t+1))) <$> T (pure (stop dummy)) q := by
  refine from_support p d n hash prior _ _ _ fun z hz _ => ?_
  exact (inactive_run p d n hash prior _ q hz
    (by simp [marker_packet p d n hash dummy prior q hz])).2

variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (dummy : Packet) (x : BLSScalar)
local notation "P" => random p d n hash cyclic w dummy

theorem random_clipped_of_eligible
    (ok : ∀ rnd : Honest.Draw d, Honest.keep p w rnd.t rnd.rho = true →
      Eligible p d w rnd.t rnd.rho x) (t : ℕ) (ht : 3 ≤ t) :
    U P 3 t =ᵈ (fun z : Replay.Saved × ℕ => (z.1, min z.2 (t+1))) <$> T P 3 := by
  refine from_support p d n hash prior _ _ _ fun z hz long => ?_
  rw [support_eq_of_evalDistEq (random_replay p d n hash prior cyclic w dummy),
      mem_support_bind_iff] at hz
  obtain ⟨rnd,_,hr⟩ := hz
  rw [fixed] at hr
  split at hr
  · rename_i keep
    have h := Replay.HonestRun.prior_clip_on p d n hash cyclic w rnd prior x (ok rnd keep) hr
    rw [keepOriginal,ite_eq_left (show 4 < z.2 by omega)] at h
    exact (Prod.mk.inj (Prod.mk.inj h).1).2.symm
  · exact (inactive_run p d n hash prior _ 3 hr
      (by simp [marker_packet p d n hash dummy prior 3 hr])).2

variable (ready : Honest.Ready p d w x)
include ready

theorem random_clipped_at (t : ℕ) (ht : 3 ≤ t) :
    U P 3 t =ᵈ (fun z : Replay.Saved × ℕ => (z.1, min z.2 (t+1))) <$> T P 3 :=
  random_clipped_of_eligible p d n hash prior cyclic w dummy x
    (fun rnd => Honest.eligible p d w x rnd ready) t ht

theorem random_clipped :
    U P 3 3 =ᵈ (fun z : Replay.Saved × ℕ => (z.1, min z.2 4)) <$> T P 3 :=
  random_clipped_at p d n hash prior cyclic w dummy x ready 3 le_rfl

theorem random_saved (t : ℕ) (ht : 3 ≤ t) :
    Prod.fst <$> U P 3 t =ᵈ Prod.fst <$> T P 3 := by
  have law := (random_clipped_at p d n hash prior cyclic w dummy x ready t ht).map Prod.fst
  rw [Functor.map_map] at law
  exact law

end DeviceBinding.SharpDate.Bridge

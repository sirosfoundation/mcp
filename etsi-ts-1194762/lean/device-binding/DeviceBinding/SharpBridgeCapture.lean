-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeFixed

/-! Recover the exact honest replay output on a fixed presentation tape.
On a release, the original, siblings and run count are retained. The
zero counter on a stop is a projection to the wallet experiment only.
It says nothing about the cost of replaying the rejected marker. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem map_on {X Y : Type} (src : ProbComp X) (f g : X → Y)
    (same : ∀ a ∈ support src, f a = g a) : f <$> src = g <$> src := by
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  apply OracleComp.bind_congr_of_forall_mem_support _
  exact fun a ha => congrArg pure (same a ha)

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (dummy : Packet) (rnd : Honest.Draw d)
    [DecidableEq Address] (prior : Honest.Table)

def captureOf (r : Replay.Saved × ℕ) : Honest.Captured :=
  if live r.1.1.1 then Honest.save p d n hash prior r else ((none,prior),none,0)

local notation "C" => captureOf p d n hash prior
local notation "T" => Replay.trial p d n hash prior
local notation "P" => fixed p d n hash cyclic w dummy rnd
local notation "U" => Replay.threeCalls p d n hash cyclic w rnd
local notation "G" => Honest.keep p w rnd.t rnd.rho

private theorem original_support (prover : Replay.Prover) (q : ℕ)
    (budget : IsQueryBoundP prover (fun t => t.isRight = true) q)
    {r} (hr : r ∈ support (T prover q)) :
    r.1.1 ∈ support (Replay.original p d n hash prior prover) := by
  rw [← support_eq_of_evalDistEq (Replay.original_law p d n hash prior prover q budget),
    support_map]
  exact ⟨r,hr,rfl⟩

theorem marker_packet (q : ℕ) {r} (hr : r ∈ support (T (pure (stop dummy)) q)) :
    r.1.1.1 = stop dummy := by
  have law := original_support p d n hash prior (pure (stop dummy)) q
    (isQueryBoundP_pure _ _ q) hr
  simp only [Replay.original,Decoration.original,simulateQ_pure,StateT.run_pure,pure_bind,
    mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at law
  obtain ⟨word,_,eq⟩ := law
  exact congrArg Prod.fst eq

theorem stop_capture (q : ℕ) :
    C <$> T (pure (stop dummy)) q =ᵈ (pure ((none,prior),none,0) : ProbComp Honest.Captured) := by
  refine EvalDistEq.trans ?_ (EvalDistEq.map_const (T (pure (stop dummy)) q) _)
  have h := map_on (T (pure (stop dummy)) q) C (fun _ => ((none,prior),none,0)) (by
    intro r hr
    simp [captureOf,marker_packet p d n hash dummy prior q hr])
  rw [h]

theorem fixed_live {r} (hr : r ∈ support (T P 3)) :
    live r.1.1.1 = G := by
  rw [fixed] at hr
  split at hr
  · have law := original_support p d n hash prior U 3
      (Replay.three_budget p d n hash cyclic w rnd) hr
    rw [Replay.three_law,mem_support_bind_iff] at law
    obtain ⟨z,_,eq⟩ := law
    rw [support_pure,Set.mem_singleton_iff] at eq
    rw [eq]
    rfl
  · rename_i off
    rw [marker_packet p d n hash dummy prior 3 hr,stop_live]
    exact (Bool.eq_false_iff.mpr off).symm

theorem fixed_counts {r} (hr : r ∈ support (T P 3)) :
    (C r).2.2 = if G then r.2 else 0 := by
  rw [captureOf,fixed_live p d n hash cyclic w dummy rnd prior hr]
  split <;> rfl

theorem fixed_capture :
    C <$> T P 3 =ᵈ Honest.capture p d n hash cyclic w rnd prior := by
  rw [Honest.capture]
  by_cases go : G = true
  · rw [ite_eq_left go]
    have same := map_on (T P 3) C (Honest.save p d n hash prior) (by
      intro r hr
      rw [captureOf,fixed_live p d n hash cyclic w dummy rnd prior hr,ite_eq_left go])
    rw [same,fixed,ite_eq_left go]
  · rw [ite_eq_right go,fixed,ite_eq_right go]
    exact stop_capture p d n hash dummy prior 3

end DeviceBinding.SharpDate.Bridge

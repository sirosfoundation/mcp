-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeCounted
import DeviceBinding.SharpReplayCapJoint

/-! Public resampling of the complete execution count, conditional on the original.
The independent words are private to the sampler. They never enter the
recorded transcript or overwrite an answer. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


abbrev WordPrice := (Fin 3 → Option FieldWord) → Replay.Words → ℕ
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    [DecidableEq Address] (prior : Honest.Table)
local notation "O" => Replay.original p d n hash prior
variable (limit : Option ℕ) (price : WordPrice)

noncomputable def execute (P : Replay.Prover) : ProbComp (Replay.Saved × ℕ) :=
  match limit with
  | none => Replay.trial p d n hash prior P 3
  | some t => Replay.cappedTrial p d n hash prior P 3 t

noncomputable def reproduce (o : Replay.Decor) : ProbComp (Replay.Decor × ℕ) :=
  if live o.1 then
    (fun ex => (o,price (prior ∘ Replay.key p d n hash o.1) ex)) <$> ($ᵗ Replay.Words)
  else pure (o,1)

def Repriced (P : Replay.Prover) : Prop :=
  (fun z => (z.1.1,z.2)) <$> execute p d n hash prior limit P =ᵈ
    (O P >>= reproduce p d n hash prior price)

theorem reprice_stop (dummy : Packet) :
    Repriced p d n hash prior limit price (pure (stop dummy)) := by
  let P : Replay.Prover := pure (stop dummy)
  have original : (fun z => z.1.1) <$> execute p d n hash prior limit P =ᵈ O P := by
    cases limit with
    | none => exact Replay.original_law p d n hash prior P 3 (isQueryBoundP_pure _ _ 3)
    | some t => exact Replay.capped_original p d n hash prior P 3 t (isQueryBoundP_pure _ _ 3)
  refine EvalDistEq.trans ?_ (original.bind_left (reproduce p d n hash prior price))
  rw [bind_map_left,map_eq_bind_pure_comp]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
  have off : ¬ live z.1.1.1 := by
    have ho : z.1.1 ∈ support (O P) := by
      rw [← support_eq_of_evalDistEq original,support_map]
      exact ⟨z,hz,rfl⟩
    simp only [P,Replay.original,Decoration.original,simulateQ_pure,StateT.run_pure,pure_bind,
      mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ho
    obtain ⟨_,_,eq⟩ := ho
    rw [eq]
    simp
  have one : z.2 = 1 := by
    cases limit with
    | none => exact (inactive_run p d n hash prior P 3 hz off).1
    | some t => exact (inactive_capped p d n hash prior P 3 t hz off).1
  simp only [reproduce,ite_eq_right off,one,Function.comp_apply]
  exact EvalDistEq.rfl

variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (rnd : Honest.Draw d) (x : BLSScalar)
local notation "Q" => Honest.queries p d n hash cyclic w rnd
local notation "U" => Replay.threeCalls p d n hash cyclic w rnd

def OnDraw : Prop :=
  (fun z => (z.1.1,z.2)) <$> execute p d n hash prior limit U =ᵈ
    (do let o ← O U
        let extra ← $ᵗ Replay.Words
        pure (o,price (prior ∘ Q) extra))

theorem reprice_live (ready : Eligible p d w rnd.t rnd.rho x)
    (law : OnDraw p d n hash prior limit price cyclic w rnd) :
    Repriced p d n hash prior limit price U := by
  refine EvalDistEq.trans law ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
  have h := Replay.original_pass p d n hash cyclic w rnd prior x ready hz
  have on : live z.1 := by
    by_contra off
    exact inactive p d n hash x z off h.1
  rw [reproduce,ite_eq_left on,h.2,Replay.respond_key,map_eq_bind_pure_comp]
  exact EvalDistEq.rfl

end DeviceBinding.SharpDate.Bridge

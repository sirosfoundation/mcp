-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeTally

/-! Recover the charged count and the sibling-return indicator together
from the actual decorated original of the honest wallet. This includes
pre-read stops, with all verifier replies to the rejected marker. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    [DecidableEq Address] (prior : Honest.Table) (limit : Option ℕ)
local notation "O" => Replay.original p d n hash prior
local notation "Exe" => execute p d n hash prior limit

def tallyDecor (o : Replay.Decor) : ProbComp (Replay.Decor × ℕ × Bool) :=
  if live o.1 then tallyAt limit (prior ∘ Replay.key p d n hash o.1) o
  else pure (o,1,false)

def Tallied (P : Replay.Prover) : Prop :=
  (fun z => (z.1.1,z.2,z.1.2.isSome)) <$> Exe P =ᵈ
    (O P >>= tallyDecor p d n hash prior limit)

theorem stop_tallied (dummy : Packet) :
    Tallied p d n hash prior limit (pure (stop dummy)) := by
  let P : Replay.Prover := pure (stop dummy)
  have original : (fun z => z.1.1) <$> Exe P =ᵈ O P := by
    cases limit with
    | none => exact Replay.original_law p d n hash prior P 3 (isQueryBoundP_pure _ _ 3)
    | some t => exact Replay.capped_original p d n hash prior P 3 t (isQueryBoundP_pure _ _ 3)
  refine EvalDistEq.trans ?_ (original.bind_left (tallyDecor p d n hash prior limit))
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
  have stopped : z.2 = 1 ∧ z.1.2 = none := by
    cases limit with
    | none => exact inactive_run p d n hash prior P 3 hz off
    | some t => exact inactive_capped p d n hash prior P 3 t hz off
  simp only [tallyDecor,ite_eq_right off,stopped.1,stopped.2,Function.comp_apply]
  exact EvalDistEq.rfl

variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (dummy : Packet) (x : BLSScalar)
local notation "F" => fixed p d n hash cyclic w dummy
local notation "P" => random p d n hash cyclic w dummy

theorem fixed_tallied (ready : Honest.Ready p d w x) (rnd : Honest.Draw d) :
    Tallied p d n hash prior limit (F rnd) := by
  unfold fixed
  split
  · rename_i keep
    have ok := Honest.eligible p d w x rnd ready keep
    refine (eligible_tally p d n hash cyclic w rnd prior x ok limit).trans ?_
    refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun o ho => ?_)
    have pass := Replay.original_pass p d n hash cyclic w rnd prior x ok ho
    have on : live o.1 := by
      by_contra off
      exact inactive p d n hash x o off pass.1
    rw [tallyDecor,ite_eq_left on,pass.2,Replay.respond_key]
  · exact stop_tallied p d n hash prior limit dummy

theorem random_tallied (ready : Honest.Ready p d w x) :
    Tallied p d n hash prior limit P := by
  refine ((frozen_exec p d n hash prior limit cyclic w dummy).map
    (fun z => (z.1.1,z.2,z.1.2.isSome))).trans ?_
  rw [map_bind,random,sample_original,bind_assoc]
  apply EvalDistEq.bind_right
  exact fixed_tallied p d n hash prior limit cyclic w dummy x ready

end DeviceBinding.SharpDate.Bridge

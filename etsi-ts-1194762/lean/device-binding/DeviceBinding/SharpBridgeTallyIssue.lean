-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeRandomTally
import DeviceBinding.SharpBridgePublicTally

/-! Lift the joint original, count and return bit through the actual signing
call. In particular every refusal retains the real scoring replies. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Exp" => Sample.Recorded.reference Draw Regs V
variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
variable (limit : Option ℕ)
local notation "Fee" => publicTally limit r.hash
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 limit

variable (k : BLSScalarˣ) (words : List FieldWord) (prior : Honest.Table)
    (e : BLSScalar) (n : Replay.Nonce32)
local notation "p" => R.parameters k
local notation "d" => r.range (p)
local notation "u" => Replay.nonce32 n
local notation "A" => issue (p) k (R.policy (p)) (i.raw (p)) (i.point (p)) e
local notation "State" => (words, Option.map Entry.reply A)
local notation "P" => prover R r i dummy (p) State n
local notation "Cost" => execute (p) (d) (u) r.hash prior limit P
local notation "Base" => Replay.original (p) (d) (u) r.hash prior P
local notation "TraceOf" => (fun o : Replay.Decor => ((R,(State,prior),k,Option.toList A,n,o) : InputTrace Raw))

include ok
theorem tallied_reply :
    Tallied (p) (d) (u) r.hash prior limit P := by
  let params := R.parameters k
  cases hs : A with
  | none => exact stop_tallied params (r.range params) (Replay.nonce32 n) r.hash prior limit dummy
  | some a =>
    obtain ⟨v,hv⟩ := ok () params (R.installed k)
    obtain ⟨eq,ready⟩ := ready_of_issue params (r.range params) k (R.policy params) (i.raw params) (i.point params)
      (i.holder params) v (R.setup k) hv e hs
    have req : Honest.request (R.policy params) (i.raw params) (i.point params) = some a.input := by
      rw [eq]
      exact request_eq params (r.range params) k (R.policy params) (i.raw params) (i.point params)
        (i.holder params) v (R.setup k) hv
    have actual : prover R r i dummy params (words,some a.reply) n =
        random params (r.range params) (Replay.nonce32 n) r.hash R.cyclic
          (credential (i.holder params) a.input a.reply) dummy := by
      unfold prover
      dsimp only
      erw [req]
      rfl
    simp only [Option.map_some]
    rw [actual]
    exact random_tallied params (r.range params) (Replay.nonce32 n) r.hash prior limit R.cyclic
      _ dummy k ready

theorem issue_tally :
    (fun z => (TraceOf z.1.1,z.2,z.1.2.isSome)) <$> Cost =ᵈ (do
      let o ← Base
      let t := TraceOf o
      Prod.mk t <$> Fee (observe r (inspect r t))) := by
  let f (z : Replay.Decor × ℕ × Bool) := (TraceOf z.1,z.2)
  have L := (tallied_reply R r i dummy ok limit k words prior e n)
  unfold Tallied at L
  have E := L.map f
  rw [Functor.map_map,map_bind] at E
  refine E.trans ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun o ho => ?_)
  cases hs : A with
  | none =>
    rw [hs] at ho
    change o ∈ support (Replay.original (p) (d) (u) r.hash prior (pure (stop dummy))) at ho
    simp only [Replay.original,Decoration.original,simulateQ_pure,StateT.run_pure,pure_bind,
      mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ho
    obtain ⟨_,_,eq⟩ := ho
    simp only [f,hs,tallyDecor,eq,stop_live,Bool.false_eq_true,ite_false,
      Option.map_none,publicTally_refusal,map_pure]
    exact EvalDistEq.rfl
  | some a =>
    simp only [f,hs,Option.map_some,publicTally_signed,tallyDecor]
    by_cases on : live o.1
    · simp only [on,ite_true,tallyAt,map_bind,map_pure]
      exact EvalDistEq.rfl
    · simp only [ite_eq_right on,map_pure]
      exact EvalDistEq.rfl

end DeviceBinding.SharpDate.Bridge

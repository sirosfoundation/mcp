-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeCountLift
import DeviceBinding.SharpReplayCapCost

/-! Public sampling of a replay count. The extra words are local
randomness. There are no writes to the original cache and no inspection
of issuer scalars, signing coins, logs or credentials. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type}
variable (price : (Fin 3 → Option FieldWord) → Replay.Words → ℕ)

def priceInputs (hash : Digest) (v : Ordinary Raw) : Option (Fin 3 → Option FieldWord) :=
  let a := v.2.2.2.2
  match a.outcome.1,a.outcome.2.1.1 with
  | some n,some o => some (v.1.2 ∘ Honest.readQueries a.params a.request n hash o)
  | _,_ => none

noncomputable def publicCost (hash : Digest) (v : Ordinary Raw) : ProbComp ℕ :=
  match priceInputs hash v with
  | some old => price old <$> ($ᵗ Replay.Words)
  | none => pure 1

noncomputable def publicPrice (hash : Digest) (v : Ordinary Raw) : ProbComp ℕ :=
  publicCost Replay.HonestRun.capCost hash v

theorem publicCost_fields {Other : Type} (hash : Digest) (v : Ordinary Raw)
    (w : Ordinary Other)
    (prior : v.1.2 = w.1.2)
    (params : v.2.2.2.2.params = w.2.2.2.2.params)
    (range : v.2.2.2.2.request = w.2.2.2.2.request)
    (nonce : v.2.2.2.2.outcome.1 = w.2.2.2.2.outcome.1)
    (packet : v.2.2.2.2.outcome.2.1.1 = w.2.2.2.2.outcome.2.1.1) :
    publicCost price hash v = publicCost price hash w := by
  simp only [publicCost,priceInputs,prior,params,range,nonce,packet]

theorem publicPrice_fields {Other : Type} (hash : Digest) (v : Ordinary Raw)
    (w : Ordinary Other)
    (prior : v.1.2 = w.1.2)
    (params : v.2.2.2.2.params = w.2.2.2.2.params)
    (range : v.2.2.2.2.request = w.2.2.2.2.request)
    (nonce : v.2.2.2.2.outcome.1 = w.2.2.2.2.outcome.1)
    (packet : v.2.2.2.2.outcome.2.1.1 = w.2.2.2.2.outcome.2.1.1) :
    publicPrice hash v = publicPrice hash w :=
  publicCost_fields _ hash v w prior params range nonce packet

variable [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules)
    (words : List FieldWord) (prior : Honest.Table) (σ : Signature)
    (k : BLSScalarˣ) (log : Online.Log Raw) (tag : Replay.Nonce32) (o : Replay.Decor)

local notation "p" => R.parameters k
local notation "d" => r.range (p)
local notation "n" => Replay.nonce32 tag
local notation "Seen" => observe r (inspect r (R,((words,some σ),prior),k,log,tag,o))
local notation "Old" => (prior ∘ Replay.key (p) (d) (n) r.hash (Prod.fst o))
local notation "Refusal" => observe r (inspect r (R,((words,none),prior),k,log,tag,o))

theorem priceInputs_signed :
    priceInputs r.hash Seen = if live o.1 then some Old else none := by
  have addr : Honest.readQueries (p) (d) (n) r.hash o.1 =
      Replay.key (p) (d) (n) r.hash o.1 := by
    funext j
    fin_cases j <;> rfl
  by_cases on : live o.1 <;>
    simp [priceInputs,observe,inspect,shown,Online.attach,fromTrial,publish,Privacy.view,
      Profile.Prefix.scope,Profile.context,decode,on,Honest.restore,addr]

theorem publicCost_signed :
    publicCost price r.hash Seen =
      if live o.1 then price Old <$> ($ᵗ Replay.Words) else pure 1 := by
  rw [publicCost,priceInputs_signed]
  by_cases on : live o.1 <;> simp [on]

theorem publicCost_tag :
    publicCost price r.hash Seen =ᵈ
      ((fun ex => if live o.1 then price Old ex else 1) <$> ($ᵗ Replay.Words)) := by
  rw [publicCost_signed]
  by_cases on : live o.1
  · simp only [on,ite_true]
    exact EvalDistEq.rfl
  · simp only [ite_eq_right on]
    rw [map_eq_pure_bind]
    exact (EvalDistEq.bind_const ($ᵗ Replay.Words) (pure 1)).symm

theorem publicCost_refusal : publicCost price r.hash Refusal = pure 1 := rfl

theorem publicPrice_signed :
    publicPrice r.hash Seen =
      if live o.1 then Replay.HonestRun.capCost Old <$> ($ᵗ Replay.Words) else pure 1 :=
  publicCost_signed Replay.HonestRun.capCost R r words prior σ k log tag o

theorem publicPrice_tag :
    publicPrice r.hash Seen =ᵈ
      ((fun ex => if live o.1 then Replay.HonestRun.capCost Old ex else 1) <$>
        ($ᵗ Replay.Words)) :=
  publicCost_tag Replay.HonestRun.capCost R r words prior σ k log tag o

theorem publicPrice_refusal : publicPrice r.hash Refusal = pure 1 :=
  publicCost_refusal Replay.HonestRun.capCost R r words prior k log tag o

end DeviceBinding.SharpDate.Bridge

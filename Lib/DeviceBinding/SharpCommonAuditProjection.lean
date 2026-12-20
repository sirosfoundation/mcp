-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonSampleAudit

/-! Erasing just the private readout and count gives the unfiltered ordinary issuer observation, for each key and after sampling. Both signing refusals and the wallet guard remain in the law. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


section Fixed

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (side : Bool) [DecidableEq Address]
local notation "E" => (fun _ : Address => (none : Option FieldWord))
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "Next" => auditProceed p d hash cyclic policy i j nonce side
local notation "Coins" => auditCoins p d hash cyclic x policy i j nonce side
local notation "Actual" => auditReal p d hash cyclic x policy i j nonce side

theorem auditReal_project :
    Prod.fst <$> Actual =ᵈ real p d hash cyclic x policy i j nonce E side := by
  rw [auditReal_law,real_law,map_bind]
  refine EvalDistEq.bind_right _ fun e => ?_
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun f => ?_
  rw [auditCoins,onCoins,Functor.map_map]
  generalize receipts p x policy i j e f = answers
  rcases answers with ⟨a,b⟩
  cases a <;> cases b <;> simp only [auditProceed,proceed,map_pure]
  · exact EvalDistEq.rfl
  · exact EvalDistEq.rfl
  · exact EvalDistEq.rfl
  rename_i a b
  cases request policy i.raw i.point <;> cases request policy j.raw j.point <;>
    simp only [map_pure,map_bind,Functor.map_map]
  · exact EvalDistEq.rfl
  · exact EvalDistEq.rfl
  · exact EvalDistEq.rfl
  rename_i u v
  refine EvalDistEq.bind_right _ fun n => ?_
  let w := choose (credential i.scalar u a) (credential j.scalar v b) side
  have eq := (audited_project p d n hash cyclic w).map
    (fun z => (evidence p d x policy E (some a,some b) (ledger i j e f),
      some (n,Privacy.scored p d n hash x z)))
  rw [Functor.map_map] at eq
  exact eq

end Fixed

variable {Raw : Type} [DecidableEq Address]
    (s : Scope) (R : Registration Raw) (i j : Inputs Raw) (side : Bool)

theorem sampleAudit_project (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    Prod.fst <$> sampleAudit s R i j side =ᵈ sampled s R i j side := by
  rw [sampleAudit_law,sampled_law,map_bind]
  refine EvalDistEq.bind_right _ fun k => ?_
  unfold atKey
  dsimp only
  rw [empty _ (R.installed k)]
  exact auditReal_project (R.parameters k) _ _ R.cyclic k _ _ _ _ _

end DeviceBinding.SharpDate.Honest.Online.Common

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecAuditClient

/-! Erasing the replay data restores the actual privacy experiment without any admission, key or cache hypothesis. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {L N D : ℕ} {Raw : Type} (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (i j : Holder L Raw)
    (nonce : ProbComp PluginNonce) (initial : Table L N D) (side : Bool) [DecidableEq (Address L N D)]
local notation "Actual" => auditReal p hash cyclic x policy i j nonce initial side

theorem auditReal_project :
    Prod.fst <$> Actual =ᵈ real p hash cyclic x policy i j nonce initial side := by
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
  have eq := (audited_project p n hash cyclic w initial).map
    (fun z => (evidence p x policy initial (some a,some b) (ledger i j e f),
      some (n,Privacy.scored p n hash x z)))
  rw [Functor.map_map] at eq
  exact eq

end DeviceBinding.SharpVec.Honest.Online.Common

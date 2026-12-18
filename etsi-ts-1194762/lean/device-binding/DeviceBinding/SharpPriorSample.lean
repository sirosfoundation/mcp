-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorClient
import DeviceBinding.SharpCommonSampleAudit

/-! The table is fixed by the installation and the issuer key. The whole ordinary observation, including the table on a stop, is the first projection. Starting empty gives the previous experiment exactly. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192




variable {Raw : Type} [DecidableEq Address]
    (s : Scope) (R : Registration Raw) (i j : Inputs Raw) (side : Bool)

noncomputable def registeredAudit (params : Parameters) :
    OracleComp (SignerSpec Raw) (Replies × AuditPresentation) :=
  let p := R.forIssuer params.issuer
  auditClient p (s.range p) s.hash R.cyclic (R.policy p) (holderAt i p) (holderAt j p)
    (s.nonce p) (s.prior p) side p

theorem registeredAudit_calls (params : Parameters) :
    IsQueryBoundP (registeredAudit s R i j side params) (fun t => t.isRight = true) 2 :=
  audit_calls (R.forIssuer params.issuer) _ _ R.cyclic _ _ _ _ _ _

noncomputable def sampleAudit : ProbComp (AuditView Raw) := do
  let k ← keys
  let p := R.parameters k
  (fun z => keepView p (s.range p) s.hash k (R.policy p) (s.prior p) z.1.1 z.2 z.1.2) <$>
    (simulateQ (signer p k (R.policy p)) (registeredAudit s R i j side p)).run []

noncomputable def auditAtKey (k : BLSScalarˣ) : ProbComp (AuditView Raw) :=
  let p := R.parameters k
  auditReal p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p) (holderAt j p)
    (s.nonce p) (s.prior p) side

theorem sampleAudit_law :
    sampleAudit s R i j side = keys >>= auditAtKey s R i j side := rfl

theorem sampleAudit_empty (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    sampleAudit s R i j side = Common.sampleAudit s R i j side := by
  rw [sampleAudit_law,Common.sampleAudit_law]
  refine bind_congr fun k => ?_
  unfold auditAtKey
  dsimp only
  rw [empty _ (R.installed k)]
  rfl

section Fixed


variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table) (side : Bool)
local notation "Actual" => auditReal p d hash cyclic x policy i j nonce initial side

theorem auditReal_project :
    Prod.fst <$> Actual =ᵈ real p d hash cyclic x policy i j nonce initial side := by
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
  have eq := (audited_project p d n hash cyclic w initial).map
    (fun z => (evidence p d x policy initial (some a,some b) (ledger i j e f),
      some (n,Privacy.scored p d n hash x z)))
  rw [Functor.map_map] at eq
  exact eq

end Fixed


theorem sampleAudit_project :
    Prod.fst <$> sampleAudit s R i j side =ᵈ sampled s R i j side := by
  rw [sampleAudit_law,sampled_law,map_bind]
  refine EvalDistEq.bind_right _ fun k => ?_
  exact auditReal_project (R.parameters k) _ _ R.cyclic k _ _ _ _ _ _

end DeviceBinding.SharpDate.Honest.Online.Common.Prior

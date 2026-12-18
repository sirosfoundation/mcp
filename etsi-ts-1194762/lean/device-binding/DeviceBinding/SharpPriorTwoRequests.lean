-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorContact

/-! One showing on a common pre-existing logical table. The choice remains private even with the actual issuance view, verdict, final table, count and recovery bit. The count and bit can be regenerated from a real showing. Actual contact with a previous reply is charged only in the recovery rate. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display auditObserve IssuerView)
open Eligibility (AdmittedWhenSignable BothSignable forced mass)
variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)
local notation "T" => sampleAudit s R i j
variable (ok : AdmittedWhenSignable R i j s)
open Privacy.SameDateShow (observe unpack unpack_observe)
open Privacy.SameDateShow.Prior (publicDisplay)
local notation "O" => sampled s R i j
include ok

theorem ordinary :
    O false =ᵈ O true := by
  refine (sampleAudit_project s R i j false).symm.trans ?_
  refine EvalDistEq.trans ?_ (sampleAudit_project s R i j true)
  have same := (choices s R i j ok).map (fun v => unpack v.1)
  have forget : (fun z : AuditView Raw => unpack (display z).1) =
      (Prod.fst : AuditView Raw → View Raw) := by
    funext z
    exact unpack_observe z.1
  rw [Functor.map_map,Functor.map_map,forget] at same
  exact same

theorem two_requests :
    (∀ side p, IsQueryBoundP (registeredAudit s R i j side p) (fun t => t.isRight = true) 2) ∧
    (O false =ᵈ O true) ∧
    (display <$> T false =ᵈ display <$> T true) ∧
    (∀ test : IssuerView Raw → ℕ → Prop,
      Pr{let z ← T false}[test (auditObserve z) z.2.2 ∧ FirstMatch s R i j false z] =
      Pr{let z ← T true}[test (auditObserve z) z.2.2 ∧ FirstMatch s R i j true z]) ∧
    ∀ side,
      (Prod.fst <$> T side =ᵈ O side) ∧
      (display <$> T side =ᵈ (O side >>= publicDisplay s.hash)) ∧
      (∀ z ∈ support (T side),
        ((display z).2.2 = true ↔ FirstMatch s R i j side z) ∧
        z.2.2 ≤ 4 ∧ (z.2.2 = 0 ↔ ¬ ReachedWith Passed z.1) ∧
        (0 < z.2.2 ↔ ReachedWith Passed z.1)) ∧
      Pr{let z ← T side}[ReachedWith (fun _ => True) z.1] = mass R i j * (1 - fee) ^ 2 ∧
      Pr{let z ← T side}[ReachedWith Passed z.1] = mass R i j * (1 - fee) ^ 4 ∧
      Pr{let z ← T side}[FirstMatch s R i j side z] =
        (mass R i j * (1 - fee) ^ 4 - Pr{let z ← O side}[Touched s.hash z]) *
          Replay.HonestRun.hitRate ∧
      ((∃ z ∈ support (T side), FirstMatch s R i j side z) ↔
        ∃ z ∈ support (O side), FreshView s.hash z) := by
  refine ⟨registeredAudit_calls s R i j,ordinary s R i j ok,choices s R i j ok,
    observations s R i j ok,fun side => ?_⟩
  obtain ⟨reach,accept,_⟩ := rates s R i j ok side
  exact ⟨sampleAudit_project s R i j side,display_law s R i j ok side,
    fun z hz => ⟨bit s R i j ok side hz,count s R i j ok side hz⟩,
    reach,accept,touched_rate s R i j ok side,positive_iff s R i j ok side⟩

end DeviceBinding.SharpDate.Honest.Online.Common.Prior

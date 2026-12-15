-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateRelease
import DeviceBinding.DateTwinRecovery

/-! # A common DATE installation test for six signed messages

The honest observer chooses either of the two credential methods.
Both methods disclose coordinate zero and prove the range of coordinate
one. Commitments use the ordered coordinates one and two. The verifier
in this experiment rechecks the context-sensitive digest. The separately
proved recovery contract in Six.recovery bounds both original games
without taking honest execution or public simulation as premises.
-/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq GT] [DecidableEq (PSDate.Address GT 6 2 1)]
    (draw : ProbComp Nonce)
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

def pass (pub : Label GT) (z : Response GT) : Prop :=
  match pub.2,z with
  | .inl (b,_), .inl r => bPass b r
  | .inr (c,_), .inr r => pPass c pub.1 r
  | _,_ => False

def Prior (m : ℕ) : Start GT → Prop
  | .bbs σ => ∃ old : Finset BbsDate.Addresses, old.card ≤ m ∧ ∀ j, (σ j).isSome → j ∈ old
  | .ps τ => ∃ old : Finset (PSDate.Address GT 6 2 1), old.card ≤ m ∧ ∀ j, (τ j).isSome → j ∈ old

noncomputable def failure (m : ℕ) : Start GT → ℝ≥0∞
  | .bbs _ => (m : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹
  | .ps _ => 0

variable (gen : Function.Surjective fun r : BLSScalar => r • base.val)
include gen

theorem install (p : Parameters) (M : Record) (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0) (aux : IssuerSample BlsG1) (valid : aux.Valid p.x)
    (m : ℕ) (start : Start GT) (prior : Prior m start) :
    let pub := label p (M 0) start
    let real := present draw e base p M start
    Pr{let z ← real}[¬ pass pub z] ≤ failure m start ∧
    Session.tv real (simulate draw e base aux pub) ≤ (m : ℝ≥0∞) / blsOrder := by
  dsimp only
  constructor
  · cases start with
    | bbs σ =>
      obtain ⟨old,sz,h⟩ := prior
      rw [present,prEvent_map]
      exact (bReleased p M draw e σ ready num old (fun _ _ _ hit => h _ hit)).trans
        (add_le_add (ENNReal.div_le_div_right (by exact_mod_cast sz) _) le_rfl)
    | ps τ =>
      rw [present,prEvent_map,prEvent_not_eq_one_sub]
      change 1 - Pr{let z ← pView p M draw e base τ}[pPass (pPublic p) (M 0) z] ≤ 0
      rw [pReleased p M draw e base τ ready,tsub_self]
  · refine single draw e base gen p M aux start m ready ?_
    cases start with
    | bbs σ =>
      obtain ⟨old,sz,h⟩ := prior
      exact ⟨num,valid,old,(fun _ j _ _ hit => h j hit),sz⟩
    | ps τ =>
      obtain ⟨old,sz,h⟩ := prior
      exact ⟨old,(fun _ _ j _ _ hit => h j hit),sz⟩

theorem installation (p : Parameters) :
    ∃ M : Record, M 1 = 1 ∧ M 2 ≠ M 1 ∧
    (∀ n pk, SameConfig (bb p n) (pp p pk) ∧ (bb p n).admits M ∧ (pp p pk).admits M ∧
      (bb p n).indexes (bb p n).date.position = 1 ∧ (pp p pk).pos (pp p pk).date.position = 1 ∧
      (bb p n).context = contextBbs (bb p n).issuer.point ∧ (pp p pk).context = contextPs pk) ∧
    (∀ m (start : Start GT), Prior m start →
      Pr{let z ← present draw e base p M start}[¬ pass (label p (M 0) start) z] ≤ failure m start) ∧
    (∀ aux : IssuerSample BlsG1, aux.Valid p.x →
      (∀ m (start : Start GT), Prior m start →
        Session.tv (present draw e base p M start)
          (simulate draw e base aux (label p (M 0) start)) ≤ (m : ℝ≥0∞) / blsOrder) ∧
      (∀ bbs, present draw e base p M (emptyStart GT bbs) =ᵈ
        simulate draw e base aux (label p (M 0) (emptyStart GT bbs)))) := by
  obtain ⟨M,_,_,diff,one,ready,adm,_,_,num,_⟩ := DatePm.Ordered.feasible p (nonce 0)
  refine ⟨M,one,diff,fun n pk => ?_,fun m start h => ?_,fun aux valid => ?_⟩
  · obtain ⟨same,_,left,right,_,i,j⟩ := registration p n pk
    exact ⟨same,adm,ready.admits,i,j,left,right⟩
  · let aux : IssuerSample BlsG1 := ⟨⟨Bm p.gen p.domain M,num⟩,p.x • Bm p.gen p.domain M⟩
    exact (install draw e base gen p M ready num aux rfl m start h).1
  · exact ⟨fun m start h => (install draw e base gen p M ready num aux valid m start h).2,
      fresh draw e base gen p M ready num aux valid⟩

end DeviceBinding.DateComparison.Six

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.OnlineReductions
import Socket.Credential.AdaptiveSession
import Socket.Credential.IndependentProduct

/-! # C1 feasibility: public continuation after ordinary entitled issuance

A continuation using only the public key, client state, live table and
local coins makes no new signing query. The surrounding challenger retains
the exact successful encoded log, including order and duplicates.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [SampleableType Chal]
variable {Nonce R₁ R₂ T W : Type}
variable (X : Pair I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)
  (K : I.Public → A.St → Cache H Chal → ProbComp W)

noncomputable def cutClient (pk : I.Public) :
    OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) W := do
  let (st, t) ← (simulateQ (Issuance.forward X.frame.enc X.frame.admits)
    (A.phase1 pk)).run (fun _ => none)
  liftComp (K pk st t) (unifSpec + Issuance.Send F R₁ R₂ L)

variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
include hs

theorem cut_calls (pk : I.Public) :
    IsQueryBoundP (X.cutClient A K pk) (fun q => q.isRight = true) s := by
  unfold cutClient
  refine isQueryBoundP_bind (n := s) (m := 0) (X.forward_budget _ s (hs pk) _) ?_
  rintro ⟨st,t⟩ _
  exact coin_free _

theorem cut_law :
    onlineTrial J (X.cutClient A K) =ᵈ (do
      let (k,st,t,log) ← X.onlineStart J A
      (fun z => (k,z,log.map fun m => X.frame.enc ∘ m)) <$> K (I.pk k) st t) := by
  refine (onlineTrial_law J s _ (X.cut_calls A K s hs)).symm.trans ?_
  simp only [machineTrial,onlineStart,bind_assoc,pure_bind]
  refine EvalDistEq.bind EvalDistEq.rfl fun k => ?_
  let finish (st : A.St) (σ : Cache H Chal) (log : List (Fin L → Msg)) :=
    (fun z => (k,z,log.map fun m => X.frame.enc ∘ m)) <$> K (I.pk k) st σ
  refine EvalDistEq.trans ?_ (J.onlinePhase_law k X.frame.enc X.frame.admits s
    (A.phase1 (I.pk k)) s (hs _) (fun _ => none) [] finish)
  refine EvalDistEq.bind EvalDistEq.rfl fun t => ?_
  have h := (J.install s).phaseWorld k X.frame.enc X.frame.admits
    (A.phase1 (I.pk k)) (fun _ => none) t []
  simp only [List.map_nil] at h
  simp only [cutClient,simulateQ_bind,StateT.run_bind,h,bind_map_left,map_bind]
  refine EvalDistEq.bind EvalDistEq.rfl fun ⟨st,σ,last,log⟩ => ?_
  simp only [finish,Machine.signImpl_liftComp,Functor.map_map]
  exact EvalDistEq.rfl

theorem cut_distance (B : I.Key → A.St → Cache H Chal → ProbComp W)
    (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (δ : I.Public → A.St → Cache H Chal → ℝ≥0∞)
    (one : ∀ k st t, CacheSize t q₁ → Session.tv (B k st t) (K (I.pk k) st t) ≤ δ (I.pk k) st t) :
    Session.tv (do
      let (k,st,t,log) ← X.onlineStart J A
      (fun z => (k,z,log.map fun m => X.frame.enc ∘ m)) <$> B k st t)
      (onlineTrial J (X.cutClient A K)) ≤
      Session.average (X.onlineStart J A) (fun z => δ (I.pk z.1) z.2.1 z.2.2.1) := by
  let : MeasurableSpace (I.Key × W × List (Fin L → F)) := ⊤
  rw [Session.tv,measureETVDist_congr EvalDistEq.rfl (X.cut_law J A K s hs)]
  refine (Session.weighted (X.onlineStart J A) (X.onlineStart J A) _ _ _ ?_).trans_eq
    (by rw [Session.same,zero_add])
  rintro ⟨k,st,t,log⟩ hz
  rw [← support_eq_of_evalDistEq (X.onlineStart_law J A s hs)] at hz
  have size := (X.machineStart_support (J.install s) A q₁ hq₁ hz).1
  exact (Independent.distance_map (fun z => (k,z,log.map fun m => X.frame.enc ∘ m))
    (B k st t) (K (I.pk k) st t)).trans (one k st t size)

end Socket.Credential.Pair

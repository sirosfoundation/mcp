-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MixedTreeTrace
import Socket.Credential.MixedOnline
import Socket.Proofs.UnforgeT.Bound

/-! # One online signing prefix and the exact counted tree experiment

Every hash entry binds the same fresh nonce. A proof may need several
such entries. The original, prior-hit and extractor laws are separate.
The challenger alone keeps the successful raw log and key sample. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Mixed
open Star

variable {F G Msg H Chal Out : Type} {L P M : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin M → Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Mixed (P := P) I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)

local notation "Base" => I.Key × List (Fin L → Msg) × Nonce × Out × (Fin M → Chal)

open Rewinding

abbrev Witnesses := ∀ t, (X.layout.proof t).Wit S

def project {K V N O C E : Type} (z : (K × List V × N × O × C) × E) :=
  (z.1.1,z.1.2.1,z.1.2.2.1,z.2)

noncomputable def onlineOriginal :
    ProbComp (I.Key × List (Fin L → Msg) × Nonce × Out × (Fin M → Chal)) := do
  let (k,st,σ,log) ← X.onlineStart J A
  let n ← $ᵗ Nonce
  (fun r => (k, log, n, r)) <$> game2 S σ (A.phase2 st n)

open Classical in
noncomputable def prior (binds : ∀ i, Stmt i → Nonce → Prop)
    (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) : ProbComp Bool := do
  let (_,_,σ,_) ← X.onlineStart J A
  let n ← $ᵗ Nonce
  return decide (NonceHit S binds σ n)

omit [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] in
theorem prior_le [Fintype Nonce]
    (binds : ∀ i, Stmt i → Nonce → Prop) (ν : Fin M → ℕ)
    (hν : NonceBoundT binds ν) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let b ← prior X J binds A}[b = true] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce := by
  unfold prior
  refine prEvent_bind_le_of_support _ _ _ fun x hx => ?_
  obtain ⟨k, st, σ, log⟩ := x
  have bound := (X.onlineStart_support J A q₁ hq₁ hx).1
  refine le_trans (le_of_eq ?_) (prEvent_nonceHit_le S binds ν hν σ q₁ bound)
  simp

noncomputable def retained :
    ProbComp (((I.Key × List (Fin L → Msg) × Nonce × Out × (Fin M → Chal)) ×
      X.Ext) × ℕ) := do
  let (k,st,σ,log) ← X.onlineStart J A
  let n ← $ᵗ Nonce
  (fun r => (((k, log, n, Trace.fromLive σ S r.1.1),r.1.2),r.2)) <$>
    TreeTrace.replay S X.layout q₂ (phase2Prover A st σ n)

theorem retained_extractor :
    (fun z => (project z.1, z.2)) <$> X.retained J A q₂ = X.onlineRecovery J A q₂ := by
  simp only [retained,onlineRecovery,map_bind,Functor.map_map]
  refine bind_congr fun ⟨k, st, σ, log⟩ => bind_congr fun n => ?_
  rw [← TreeTrace.forget_law,Functor.map_map]
  rfl

theorem retained_original
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (fun z => z.1.1) <$> X.retained J A q₂ =ᵈ X.onlineOriginal J A := by
  simp only [retained, onlineOriginal, map_bind, Functor.map_map]
  apply EvalDistEq.bind_right
  rintro ⟨k,st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  have law := TreeTrace.original_law S X.layout σ (A.phase2 st n) q₂
    (isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n))
  simpa only [Functor.map_map,Function.comp_def,phase2Prover] using law.map (fun r => (k,log,n,r))

theorem retained_agrees {z} (hz : z ∈ support (X.retained J A q₂))
    {o : Out} {π : X.Witnesses} (hs : z.1.2 = some (o,π)) :
    z.1.1.2.2.2.1 = o := by
  simp only [retained,mem_support_bind_iff,support_map] at hz
  obtain ⟨⟨k,st,σ,log⟩,_,n,_,r,hr,rfl⟩ := hz
  exact (TreeTrace.same_original S X.layout q₂ _ hr hs).1

open MeasureTheory in
private theorem uniformCalls {α β : Type} (draw : ProbComp α) (next : α → ProbComp (β × ℕ))
    (bound : ℝ≥0∞) (h : ∀ a, expectedCalls (next a) ≤ bound) :
    expectedCalls (draw >>= next) ≤ bound := by
  let : MeasurableSpace α := ⊤
  rw [expectedCalls_bind]
  calc
    _ ≤ ∫⁻ _, bound ∂𝒟[draw] := lintegral_mono h
    _ = bound * 𝒟[draw] Set.univ := lintegral_const _
    _ ≤ bound := mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)

theorem retained_cost :
    expRuns (X.retained J A q₂) ≤ 1 + (q₂ + M) * ∑ t, ((X.layout.proof t).sizeK' - 1 : ℝ≥0∞) := by
  have cost := expectedCalls_map_output project (X.retained J A q₂)
  rw [X.retained_extractor J A q₂, ← expRuns_eq_expectedCalls, ← expRuns_eq_expectedCalls] at cost
  rw [← cost, onlineRecovery, expRuns_eq_expectedCalls]
  refine uniformCalls _ _ _ fun ⟨k, st, σ, log⟩ => ?_
  refine uniformCalls _ _ _ fun n => ?_
  rw [expectedCalls_map_output (fun r : X.Ext => (k,log,n,r)), ← expRuns_eq_expectedCalls]
  exact treeExtractor_costK' S X.layout (phase2Prover A st σ n) q₂

theorem source_signed (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    {z} (hz : z ∈ support (X.retained J A q₂)) :
    ∀ m ∈ z.1.1.2.1, X.Issued J z.1.1.1 m := by
  simp only [retained,mem_support_bind_iff,support_map] at hz
  obtain ⟨⟨k,st,σ,log⟩,hp,n,_,r,_,rfl⟩ := hz
  exact (X.onlineStart_support J A q₁ hq₁ hp).2

end Socket.Credential.Mixed

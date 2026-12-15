-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ReplayTrace
import Socket.Credential.Unforge

/-! # Retained original, raw log and all verifier replies

The two projections give the original game and the actual counted
extractor, respectively. Both statements concern arbitrary outcomes,
including rejection, earlier reads and an empty log.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star Rewinding

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Issuance I R₁ R₂)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)



noncomputable def retained :
    ProbComp (((I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) ×
      ExtOut Out Proof) × ℕ) := do
  let k ← J.keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (J.offer X.frame.enc X.frame.admits k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  (fun r => (((k, log, n, Trace.fromLive σ S r.1.1),r.1.2),r.2)) <$>
    Trace.replay S X.slots q₂ (phase2Prover A st σ n)

def here {K M N O C E : Type} (z : (K × List M × N × O × C) × E) :=
  (z.1.1,z.1.2.1,z.1.2.2.1,z.2)

theorem retained_extractor :
    (fun z => (here z.1, z.2)) <$> X.retained J A q₂ = X.recovery J A q₂ := by
  simp only [retained,recovery,recoveryK,map_bind,Functor.map_map]
  refine bind_congr fun k => bind_congr fun ⟨st, σ, log⟩ => bind_congr fun n => ?_
  rw [← Trace.forget_law,Functor.map_map]
  rfl

theorem retained_original
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (fun z => z.1.1) <$> X.retained J A q₂ =ᵈ X.original J A := by
  simp only [retained, original, map_bind, Functor.map_map]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  rintro ⟨st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  have law := Trace.original_law S X.slots σ (A.phase2 st n) q₂
    (isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n))
  simpa only [Functor.map_map,Function.comp_def,phase2Prover] using law.map (fun r => (k,log,n,r))

theorem retained_agrees {z} (hz : z ∈ support (X.retained J A q₂))
    {o : Out} {π : ∀ i, Proof i} (hs : z.1.2 = some (o,π)) :
    z.1.1.2.2.2.1 = o := by
  simp only [retained,mem_support_bind_iff,support_map] at hz
  obtain ⟨k,_,⟨st,σ,log⟩,_,n,_,r,hr,rfl⟩ := hz
  exact (Trace.same_original S X.slots q₂ _ hr hs).1

theorem retained_cost {d : ℕ} (hd : HashMult S d) :
    expRuns (X.retained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  have cost := Rewinding.expectedCalls_map_output here (X.retained J A q₂)
  rw [X.retained_extractor J A q₂, ← expRuns_eq_expectedCalls, ← expRuns_eq_expectedCalls] at cost
  rw [← cost]
  exact X.recovery_cost J hd A q₂

def Accepted (binds : ∀ i, Stmt i → Nonce → Prop)
    (z : I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) : Prop :=
  S.accepts z.2.2.2.1 z.2.2.2.2 = true ∧ X.frame.pkOf z.2.2.2.1 = I.pk z.1 ∧
  ∀ i, binds i (S.stmt i z.2.2.2.1) z.2.2.1

def Compatible (binds : ∀ i, Stmt i → Nonce → Prop)
    (z : (I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) × ExtOut Out Proof) :
    Prop := X.Candidate binds (fun _ => True) z.1.1 z.1.2.2.1 z.2

end Socket.Credential.Pair

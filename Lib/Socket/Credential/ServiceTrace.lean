-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.EntitledCut
import Socket.Credential.PairReplayRecord

/-! # Final reader after a pre-challenge service

Q keeps the history B separate from the entitled successful log. The
final prover sees only its state and the final nonce. Only the last
phase is replayed. Keep the entire history with the original packet. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair.Service
open Star FirstAccepting Rewinding

variable {F G Msg H Chal Out B : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)
  (Q : ProbComp (I.Key × B × A.St × Cache H Chal × List (Fin L → Msg))) (q₂ : ℕ)

noncomputable def ordinary (V : StarSetting (P+1) Stmt Proof Commit H Chal Out) :
    ProbComp (B × I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) := do
  let (k,b,st,σ,log) ← Q
  let n ← $ᵗ Nonce
  (fun r => (b,k,log,n,r)) <$> game2 V σ (A.phase2 st n)

noncomputable def keep :
    ProbComp ((B × (I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) ×
      ExtOut Out Proof) × ℕ) := do
  let (k,b,st,σ,log) ← Q
  let n ← $ᵗ Nonce
  (fun r => ((b,(k,log,n,Trace.fromLive σ S r.1.1),r.1.2),r.2)) <$>
    Trace.replay S X.slots q₂ (phase2Prover A st σ n)

noncomputable def outputs :
    ProbComp ((I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let (k,_,st,σ,log) ← Q
  let n ← $ᵗ Nonce
  (fun r => ((k,log,n,r.1),r.2)) <$> FirstAccepting.extract S X.slots q₂ (phase2Prover A st σ n)

theorem to_outputs :
    (fun z => (here z.1.2,z.2)) <$> keep X A Q q₂ = outputs X A Q q₂ := by
  simp only [keep,outputs,map_bind,Functor.map_map]
  refine bind_congr fun ⟨_,_,_,_,_⟩ => bind_congr fun _ => ?_
  rw [← Trace.forget_law,Functor.map_map]
  rfl

theorem to_ordinary
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (fun z => (z.1.1,z.1.2.1)) <$> keep X A Q q₂ =ᵈ ordinary A Q S := by
  simp only [keep,ordinary,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  rintro ⟨k,b,st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  have law := Trace.original_law S X.slots σ (A.phase2 st n) q₂
    (isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n))
  simpa only [Functor.map_map,Function.comp_def,phase2Prover] using law.map (fun r => (b,k,log,n,r))

theorem agrees {z} (hz : z ∈ support (keep X A Q q₂))
    {o : Out} {π : ∀ i, Proof i} (hs : z.1.2.2 = some (o,π)) :
    z.1.2.1.2.2.2.1 = o := by
  simp only [keep,mem_support_bind_iff,support_map] at hz
  obtain ⟨⟨k,b,st,σ,log⟩,_,n,_,r,hr,rfl⟩ := hz
  exact (Trace.same_original S X.slots q₂ _ hr hs).1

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


theorem cost {d : ℕ} (hd : HashMult S d) :
    expRuns (keep X A Q q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  have h := expectedCalls_map_output (fun z => here z.2) (keep X A Q q₂)
  rw [to_outputs, ← expRuns_eq_expectedCalls, ← expRuns_eq_expectedCalls] at h
  rw [← h, outputs, expRuns_eq_expectedCalls]
  refine uniformCalls _ _ _ fun ⟨k,_,st,σ,log⟩ => ?_
  refine uniformCalls _ _ _ fun n => ?_
  rw [expectedCalls_map_output (fun r : ExtOut Out Proof => (k,log,n,r)), ← expRuns_eq_expectedCalls]
  simpa only [Nat.cast_add, Nat.cast_one] using
    extract_cost S X.slots d hd q₂ (phase2Prover A st σ n)

end Socket.Credential.Pair.Service

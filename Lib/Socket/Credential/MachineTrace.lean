-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineAlternatives

/-! # Retain the original when the issuer has a private state
The state is sampled and consumed only before the fresh nonce. The
verifier and the extraction experiments implement the same prefix.
The original includes the whole successful history in order.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Machine I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


open FirstAccepting Rewinding

noncomputable def machineOriginal :
    ProbComp (I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) := do
  let (k,st,σ,log) ← X.machineStart J A
  let n ← $ᵗ Nonce
  (fun r => (k, log, n, r)) <$> game2 S σ (A.phase2 st n)

open Classical in
noncomputable def machinePrior (binds : ∀ i, Stmt i → Nonce → Prop)
    (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) : ProbComp Bool := do
  let (_,_,σ,_) ← X.machineStart J A
  let n ← $ᵗ Nonce
  return decide (NonceHit S binds σ n)

omit [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] in
theorem machinePrior_le [Fintype Nonce]
    (binds : ∀ i, Stmt i → Nonce → Prop) (ν : Fin (P+1) → ℕ)
    (hν : NonceBound binds ν) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let b ← machinePrior X J binds A}[b = true] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce := by
  unfold machinePrior
  refine prEvent_bind_le_of_support _ _ _ fun x hx => ?_
  obtain ⟨k, st, σ, log⟩ := x
  have bound := (X.machineStart_support J A q₁ hq₁ hx).1
  refine le_trans (le_of_eq ?_) (prEvent_nonceHit_le S binds ν hν σ q₁ bound)
  simp

noncomputable def machineRetained :
    ProbComp (((I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) ×
      ExtOut Out Proof) × ℕ) := do
  let (k,st,σ,log) ← X.machineStart J A
  let n ← $ᵗ Nonce
  (fun r => (((k, log, n, Trace.fromLive σ S r.1.1),r.1.2),r.2)) <$>
    Trace.replay S X.slots q₂ (phase2Prover A st σ n)

theorem machineRetained_extractor :
    (fun z => (here z.1, z.2)) <$> X.machineRetained J A q₂ = X.machineRecovery J A q₂ := by
  simp only [machineRetained,machineRecovery,map_bind,Functor.map_map]
  refine bind_congr fun ⟨k, st, σ, log⟩ => bind_congr fun n => ?_
  rw [← Trace.forget_law,Functor.map_map]
  rfl

theorem machineRetained_original
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (fun z => z.1.1) <$> X.machineRetained J A q₂ =ᵈ X.machineOriginal J A := by
  simp only [machineRetained, machineOriginal, map_bind, Functor.map_map]
  apply EvalDistEq.bind_right
  rintro ⟨k,st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  have law := Trace.original_law S X.slots σ (A.phase2 st n) q₂
    (isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n))
  simpa only [Functor.map_map,Function.comp_def,phase2Prover] using law.map (fun r => (k,log,n,r))

theorem machineRetained_agrees {z} (hz : z ∈ support (X.machineRetained J A q₂))
    {o : Out} {π : ∀ i, Proof i} (hs : z.1.2 = some (o,π)) :
    z.1.1.2.2.2.1 = o := by
  simp only [machineRetained,mem_support_bind_iff,support_map] at hz
  obtain ⟨⟨k,st,σ,log⟩,_,n,_,r,hr,rfl⟩ := hz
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

theorem machineCost {d : ℕ} (hd : HashMult S d) :
    expRuns (X.machineRetained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  have cost := expectedCalls_map_output here (X.machineRetained J A q₂)
  rw [X.machineRetained_extractor J A q₂, ← expRuns_eq_expectedCalls, ← expRuns_eq_expectedCalls] at cost
  rw [← cost, machineRecovery, expRuns_eq_expectedCalls]
  refine uniformCalls _ _ _ fun ⟨k, st, σ, log⟩ => ?_
  refine uniformCalls _ _ _ fun n => ?_
  rw [expectedCalls_map_output (fun r : ExtOut Out Proof => (k,log,n,r)), ← expRuns_eq_expectedCalls]
  simpa only [Nat.cast_add, Nat.cast_one] using
    extract_cost S X.slots d hd q₂ (phase2Prover A st σ n)

private theorem averageMachine {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : β → Prop) (q : γ → Prop)
    (c : ℝ≥0∞) (h : ∀ a ∈ support mx,
      Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y] + c) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[q y] + c := by
  simpa using prEvent_bind_le_add3 mx f g g p q (fun _ => False) c
    (fun a ha => by simpa using h a ha)

theorem machineMissing [Fintype Nonce]
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.machineRetained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.Compatible binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal := by
  refine le_trans ?_ (add_le_add (X.machinePrior_le J A binds ν hν q₁ hq₁) le_rfl)
  unfold machineRetained machinePrior
  refine averageMachine _ _ _ _ _ _ fun x _ => ?_
  obtain ⟨k,st,σ,log⟩ := x
  dsimp only
  refine averageMachine _ _ _ _ _ _ fun n _ => ?_
  rw [prEvent_map]
  exact X.phase2_missing A q₂ binds hd hκ hq₂ k log st σ n

end Socket.Credential.Pair

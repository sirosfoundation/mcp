-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.OnlineReductions

/-! # Public joint recovery with fresh signing randomness and stopped clients -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)



variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg] [Fintype Nonce]
  [DecidableEq F] [DecidableEq G] [DecidableEq Msg]
variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
local notation "Tape" => J.install s
include hs

theorem onlineJointPublic (R : X.frame.PublicRelation)
    (impl : ∀ k, X.frame.Implements R k) (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.onlineRetained J A q₂ =ᵈ X.onlineOriginal J A) ∧
    Pr{let z ← X.onlineRetained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.PublicExplanation R z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + X.onlineScans J A q₂ ∧
    expRuns (X.onlineRetained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  have same := X.onlineRetained_law J A q₂ s hs
  obtain ⟨eq,fail,cost⟩ := X.machineJointPublic Tape A q₂ R impl shape binds ν hν hd hκ sound q₁ hq₁ hq₂
  rw [same.prEvent_eq,X.onlineScans_eq J A q₂ s hs] at fail
  refine ⟨(EvalDistEq.map same.symm _).trans (eq.trans (X.onlineOriginal_law J A s hs)),fail,?_⟩
  simp only [expRuns,prEvent_map,same.prEvent_eq] at cost ⊢
  exact cost

theorem onlineCappedScans (n : ℕ) (R : X.frame.PublicRelation)
    (impl : ∀ k, X.frame.Implements R k) (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.onlineCapped J A q₂ n =ᵈ X.onlineOriginal J A) ∧
    Pr{let z ← X.onlineCapped J A q₂ n}[X.Accepted binds z.1.1 ∧ ¬ X.PublicExplanation R z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + (X.onlineLimitedScans J A q₂ (n+1) +
          (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support (X.onlineCapped J A q₂ n), z.2 ≤ n+1) := by
  have same := X.onlineCapped_law J A q₂ s hs n
  obtain ⟨eq,fail,cost⟩ := X.machineCappedScans Tape A q₂ n R impl shape binds ν hν hd hκ sound q₁ hq₁ hq₂
  rw [same.prEvent_eq,X.onlineLimitedScans_eq J A q₂ (n+1) s hs] at fail
  refine ⟨(EvalDistEq.map same.symm _).trans (eq.trans (X.onlineOriginal_law J A s hs)),fail,?_⟩
  rw [← support_eq_of_evalDistEq same]
  exact cost

end Socket.Credential.Pair

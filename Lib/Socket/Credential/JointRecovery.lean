-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.RetainedLoss

/-! # One successful raw credential for the accepted original

The verifier trace is preserved in law. The failed-certificate probability
refers to the actual return on that accepted presentation, even if a
satisfying record exists. Both projections keep issuance order and nonce.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Issuance I R₁ R₂)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg] [Fintype Nonce]

def Certified (binds : ∀ i, Stmt i → Nonce → Prop)
    (z : (I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) × ExtOut Out Proof) :
    Prop := X.Compatible binds z ∧ X.HasRecord z.1.1 z.1.2.1 z.2 ∧
      ∀ o π, z.2 = some (o,π) → z.1.2.2.2.1 = o

omit [Inhabited Msg] in
theorem retained_decompose (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.retained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.Certified binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let z ← X.recovery J A q₂}[X.Miss binds z.1] := by
  rw [← X.retained_extractor J A q₂,prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _ _ ?_)
    ((prEvent_or_le _ _ _).trans (add_le_add (X.retained_missing J A q₂ binds ν hν hd hκ q₁ hq₁ hq₂) le_rfl))
  rintro z hz ⟨accepted,missing⟩
  by_cases compatible : X.Compatible binds z.1
  · right
    refine ⟨compatible,fun record => missing ⟨compatible,record,?_⟩⟩
    exact fun _ _ h => X.retained_agrees J A q₂ hz h
  · exact Or.inl ⟨accepted,compatible⟩

/-- A single public extractor, arbitrary issuer witness and failure
types, a sampled issuer and a nonce drawn only after issuance closes. -/
theorem jointRecovery (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.retained J A q₂ =ᵈ X.original J A) ∧
    Pr{let z ← X.retained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.Certified binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + X.reductions J A q₂ ∧
    expRuns (X.retained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  exact ⟨X.retained_original J A q₂ hq₂,
    (X.retained_decompose J A q₂ binds ν hν hd hκ q₁ hq₁ hq₂).trans
      (add_le_add le_rfl (X.miss_le J A q₂ binds sound q₁ hq₁)),
    X.retained_cost J A q₂ hd⟩

end Socket.Credential.Pair

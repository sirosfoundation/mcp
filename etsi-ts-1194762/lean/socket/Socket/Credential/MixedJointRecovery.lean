-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MixedPublicRecord
import Socket.Credential.MixedReductions

/-! # Acceptance and a certified return on the same mixed execution

The keyed statement does not require public verification of a credential.
It bounds a missing certificate unconditionally, with the original kept on
both sides of every failure case. -/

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

variable [Field F] [AddCommGroup G] [Module F G] [Fintype Nonce]

theorem retained_decompose (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin M → ℕ) (hν : NonceBoundT binds ν)
    {ℓ : ℕ} (consistent : ∀ t, (X.layout.proof t).Consistent S)
    (bounded : ∀ t, (X.layout.proof t).Bounded ℓ)
    (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.retained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.Certified binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (q₂ + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal) +
        Pr{let z ← X.onlineRecovery J A q₂}[
          X.Candidate binds z.1.1 z.1.2.2.1 z.1.2.2.2 ∧ ¬ X.HasRecord z.1.1 z.1.2.1 z.1.2.2.2] := by
  rw [← X.retained_extractor J A q₂,prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _ _ ?_)
    ((prEvent_or_le _ _ _).trans (add_le_add (X.retained_missing J A q₂ binds ν hν consistent bounded q₁ hq₁ hq₂) le_rfl))
  rintro z hz ⟨accepted,missing⟩
  by_cases compatible : X.Compatible binds z.1
  · right
    refine ⟨compatible,fun record => missing ⟨compatible,record,?_⟩⟩
    exact fun _ _ h => X.retained_agrees J A q₂ hz h
  · exact Or.inl ⟨accepted,compatible⟩

variable [DecidableEq F] [DecidableEq G] [DecidableEq Msg] [Inhabited Msg]

/-- A single public extractor, arbitrary issuer witness and failure
types, a sampled issuer and a nonce drawn only after issuance closes. -/
theorem jointRecovery (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin M → ℕ) (hν : NonceBoundT binds ν)
    {ℓ : ℕ} (consistent : ∀ t, (X.layout.proof t).Consistent S)
    (bounded : ∀ t, (X.layout.proof t).Bounded ℓ)
    (sound : X.Sound) (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.retained J A q₂ =ᵈ X.onlineOriginal J A) ∧
    Pr{let z ← X.retained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.Certified binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (q₂ + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal) + X.onlineScans J A q₂ ∧
    expRuns (X.retained J A q₂) ≤ 1 + (q₂ + M) * ∑ t, ((X.layout.proof t).sizeK' - 1 : ℝ≥0∞) := by
  exact ⟨X.retained_original J A q₂ hq₂,
    (X.retained_decompose J A q₂ binds ν hν consistent bounded q₁ hq₁ hq₂).trans
      (add_le_add le_rfl (X.miss_le J A q₂ binds sound s hs q₁ hq₁)),
    X.retained_cost J A q₂⟩

end Socket.Credential.Mixed

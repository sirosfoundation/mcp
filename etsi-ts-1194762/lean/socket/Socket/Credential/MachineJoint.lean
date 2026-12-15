-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineTrace
import Socket.Credential.JointPublic

/-! # One successful credential with a private stateful issuer
The setup contains one issuer key and private signer tape before
issuance. The complete raw successful log records repetitions. Replays
start strictly after issuance. All public clients, and in particular their
signing-call bounds, are unchanged. The issuer experiments themselves use
the new state machine. No equality of their advantages is assumed.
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


variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg] [Fintype Nonce]

omit [Inhabited Msg] in
theorem machineDecompose (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.machineRetained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.Certified binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let z ← X.machineRecovery J A q₂}[X.Miss binds z.1] := by
  rw [← X.machineRetained_extractor J A q₂,prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _ _ ?_)
    ((prEvent_or_le _ _ _).trans (add_le_add (X.machineMissing J A q₂ binds ν hν hd hκ q₁ hq₁ hq₂) le_rfl))
  rintro z hz ⟨accepted,missing⟩
  by_cases compatible : X.Compatible binds z.1
  · right
    refine ⟨compatible,fun record => missing ⟨compatible,record,?_⟩⟩
    exact fun _ _ h => X.machineRetained_agrees J A q₂ hz h
  · exact Or.inl ⟨accepted,compatible⟩

/-- A single public extractor, arbitrary issuer witness and failure
types, a sampled issuer and a nonce drawn only after issuance closes. -/
theorem machineJointRecovery (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.machineRetained J A q₂ =ᵈ X.machineOriginal J A) ∧
    Pr{let z ← X.machineRetained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.Certified binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + X.machineReductions J A q₂ ∧
    expRuns (X.machineRetained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  exact ⟨X.machineRetained_original J A q₂ hq₂,
    (X.machineDecompose J A q₂ binds ν hν hd hκ q₁ hq₁ hq₂).trans
      (add_le_add le_rfl (X.machineMiss_le J A q₂ binds sound q₁ hq₁)),
    X.machineCost J A q₂ hd⟩

variable [DecidableEq F] [DecidableEq G] [DecidableEq Msg]

theorem machineJointPublic (R : X.frame.PublicRelation)
    (impl : ∀ k, X.frame.Implements R k) (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.machineRetained J A q₂ =ᵈ X.machineOriginal J A) ∧
    Pr{let z ← X.machineRetained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.PublicExplanation R z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + X.machineScans J A q₂ ∧
    expRuns (X.machineRetained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  rw [X.machineScans_eq]
  obtain ⟨marginal,fail,cost⟩ := X.machineJointRecovery J A q₂ binds ν hν hd hκ sound q₁ hq₁ hq₂
  exact ⟨marginal,(prEvent_mono _ _ _ (fun _ h =>
    ⟨h.1,fun c => h.2 (X.certified_explains R sound impl shape binds c)⟩)).trans fail,cost⟩

end Socket.Credential.Pair

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineCapped
import Socket.Credential.FiniteReports

/-! # Stateful signing and capped clients with finite binding and encoding scans
This refinement leaves the individual win events unchanged.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ Tape : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Machine I R₁ R₂ Tape)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]
  [DecidableEq F] [DecidableEq G] [DecidableEq Msg] (T : ℕ)

noncomputable def machineLimitedScans : ℝ≥0∞ :=
  machineForge J (X.limitedMap A q₂ T X.authOut) +
    machineFail J (X.limitedMap A q₂ T X.failOut) +
    pedAdv X.frame.pg ((fun z => X.scanPedersen z.1.2.2.2) <$> X.machineLimited J A q₂ T) +
    encAdv X.frame.enc ((fun z => X.scanEncoding z.1.2.1 z.1.2.2.2) <$>
      X.machineLimited J A q₂ T) +
    ∑ p, X.plugAdv p ((fun z => X.pluginOut p z.1.2.2.2) <$> X.machineLimited J A q₂ T)

theorem machineLimitedScans_eq :
    X.machineLimitedScans J A q₂ T = X.machineLimitedTerms J A q₂ T := by
  have ped (ext : ExtOut Out Proof) :
      (∃ a b, X.scanPedersen ext = some (a,b) ∧ PedRel X.frame.pg a b) ↔
      ∃ a b, X.conflictOut ext = some (a,b) ∧ PedRel X.frame.pg a b := X.scanPedersen_win ext
  have enc (log : List (Fin L → Msg)) (ext : ExtOut Out Proof) :
      let a := X.scanEncoding log ext
      let b := collOut X.frame.enc X.frame.disclosed log ext
      (a.1 ≠ a.2 ∧ X.frame.enc a.1 = X.frame.enc a.2) ↔
      (b.1 ≠ b.2 ∧ X.frame.enc b.1 = X.frame.enc b.2) := X.scanEncoding_win log ext
  simp only [machineLimitedScans,machineLimitedTerms,pedAdv,encAdv,prEvent_map,ped,enc]

variable [Fintype Nonce]

theorem machineCappedScans (n : ℕ) (R : X.frame.PublicRelation)
    (impl : ∀ k, X.frame.Implements R k) (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.machineCapped J A q₂ n =ᵈ X.machineOriginal J A) ∧
    Pr{let z ← X.machineCapped J A q₂ n}[X.Accepted binds z.1.1 ∧ ¬ X.PublicExplanation R z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + (X.machineLimitedScans J A q₂ (n+1) +
          (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support (X.machineCapped J A q₂ n), z.2 ≤ n+1) := by
  rw [X.machineLimitedScans_eq J A q₂ (n+1)]
  exact X.machinePublicCapped J A q₂ n R impl shape binds ν hν hd hκ sound q₁ hq₁ hq₂

end Socket.Credential.Pair

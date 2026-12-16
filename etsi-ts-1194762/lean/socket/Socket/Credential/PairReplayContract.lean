-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PairReplayRecord

/-! # Public recovery and attribution under a shared logical oracle

The issuer signs before the nonce. There is one core and P plugins.
The input includes a phase-two program with fixed-tape replay access.
The score can inspect a public test of the original verifier transcript.
The extraction algorithm and both issuer clients are independent of it. -/

namespace Socket.Credential.Pair.ReplayRecord
open Star OracleComp OracleSpec ENNReal

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  {Nonce R₁ R₂ T : Type}
  [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  [SampleableType Nonce] [Fintype Nonce]
  [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]
  [DecidableEq F] [DecidableEq G] [DecidableEq Msg]
  (X : Pair I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)
  (R : X.frame.PublicRelation) (binds : ∀ i, Stmt i → Nonce → Prop)
  (q₁ q₂ s : ℕ) (ν : Fin (P+1) → ℕ) (d ℓ : ℕ)

local notation "Base" => I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)
local notation "Test" => I.Public → Nonce → Out → (Fin (P+1) → Chal) → Prop

def Selected (test : Test) (z : Base) : Prop :=
  X.Accepted binds z ∧ test (I.pk z.1) z.2.2.1 z.2.2.2.1 z.2.2.2.2

noncomputable def loss : ℝ≥0∞ :=
  (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
    (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + X.onlineScans J A q₂

/-- The failed-return event can hold even when an explanation exists.
The no-explanation event only refers to the unmodified original. -/
noncomputable def failure (test : Test) : ℝ≥0∞ :=
  Pr{let z ← X.onlineRetained J A q₂}[
    Selected X binds test z.1.1 ∧ ¬ Recovered X J R z.1]

noncomputable def unsupported (test : Test) : ℝ≥0∞ :=
  Pr{let z ← X.onlineOriginal J A}[
    Selected X binds test z ∧ ¬ ∃ u M, Explains X J R z u M]

omit [Fintype Nonce] [Inhabited Msg] [DecidableEq F] [DecidableEq G] [DecidableEq Msg] in
theorem unsupported_le
    (law : (fun z => z.1.1) <$> X.onlineRetained J A q₂ =ᵈ X.onlineOriginal J A)
    (test : Test) :
    unsupported X J A R binds test ≤ failure X J A R binds q₂ test := by
  rw [unsupported,← law.prEvent_eq,prEvent_map,failure]
  refine prEvent_mono _ _ _ ?_
  rintro z ⟨sel,no⟩
  refine ⟨sel,?_⟩
  rintro ⟨_,u,M,_,_,_,_,ok,_⟩
  exact no ⟨u,M,ok⟩

/-- Both projections keep the successful log, nonce and issuer key. The
extraction projection also retains the run count. The signing cap is
per public reduction. -/
def Contract : Prop :=
  ((fun z => z.1.1) <$> X.onlineRetained J A q₂ =ᵈ X.onlineOriginal J A) ∧
  ((fun z => (here z.1,z.2)) <$> X.onlineRetained J A q₂ = X.onlineRecovery J A q₂) ∧
  (∀ test : Test,
    unsupported X J A R binds test ≤ failure X J A R binds q₂ test ∧
    failure X J A R binds q₂ test ≤ loss X J A q₁ q₂ ν d ℓ) ∧
  expRuns (X.onlineRetained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) ∧
  ∀ pk, IsQueryBoundP (X.forger A q₂ pk) (fun q => q.isRight = true) s ∧
    IsQueryBoundP (X.reporter A q₂ pk) (fun q => q.isRight = true) s

theorem recover (impl : ∀ k, X.frame.Implements R k)
    (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (hν : NonceBound binds ν)
    (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Contract X J A R binds q₁ q₂ s ν d ℓ := by
  obtain ⟨law,fail,cost⟩ := X.onlineJointPublic J A q₂ s hs R impl shape binds
    ν hν hd hκ sound q₁ hq₁ hq₂
  refine ⟨law,extractor X J A q₂,fun test =>
    ⟨unsupported_le X J A R binds q₂ law test,?_⟩,cost,X.issuer_calls A q₂ s hs⟩
  refine (prEvent_mono_of_support _ _ _ ?_).trans fail
  rintro z hz ⟨⟨acc,_⟩,missing⟩
  exact ⟨acc,fun good => missing
    (of_explanation X J R binds sound acc (supported X J A q₂ hz).2 good)⟩

end Socket.Credential.Pair.ReplayRecord

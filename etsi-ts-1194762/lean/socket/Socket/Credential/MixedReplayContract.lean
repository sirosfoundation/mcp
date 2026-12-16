-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MixedJointRecovery

/-! # Public recovery and attribution for mixed tree and pair evidence

The issuer signs before the nonce. There is one core, P plugins and M
logical challenge coordinates. Each layout entry supplies a consistent
bounded proof and the corresponding reader soundness on that packet.
The input includes a phase-two program with fixed-tape replay access.
The score can inspect a public test of the original verifier transcript.
The extraction algorithm and both issuer clients are independent of it. -/

namespace Socket.Credential.Mixed
open Star OracleComp OracleSpec ENNReal

variable {F G Msg H Chal Out : Type} {L P M : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin M → Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out}
  {Nonce R₁ R₂ T : Type}
  [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  [SampleableType Nonce] [Fintype Nonce]
  [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]
  [DecidableEq F] [DecidableEq G] [DecidableEq Msg]
  (X : Mixed (P := P) I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)
  (R : X.frame.PublicRelation) (binds : ∀ i, Stmt i → Nonce → Prop)
  (q₁ q₂ s : ℕ) (ν : Fin M → ℕ)

local notation "Base" => I.Key × List (Fin L → Msg) × Nonce × Out × (Fin M → Chal)
local notation "Test" => I.Public → Nonce → Out → (Fin M → Chal) → Prop

def Selected (test : Test) (z : Base) : Prop :=
  X.Accepted binds z ∧ test (I.pk z.1) z.2.2.1 z.2.2.2.1 z.2.2.2.2

noncomputable def loss : ℝ≥0∞ :=
  (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
    (q₂ + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal) + X.onlineScans J A q₂

/-- The failed-return event can hold even when an explanation exists.
The no-explanation event only refers to the unmodified original. -/
noncomputable def failure (test : Test) : ℝ≥0∞ :=
  Pr{let z ← X.retained J A q₂}[
    Selected X binds test z.1.1 ∧ ¬ Recovered X J R z.1]

noncomputable def unsupported (test : Test) : ℝ≥0∞ :=
  Pr{let z ← X.onlineOriginal J A}[
    Selected X binds test z ∧ ¬ ∃ u M, Explains X J R z u M]

omit [Fintype Nonce] [Inhabited Msg] [DecidableEq F] [DecidableEq G] [DecidableEq Msg] in
theorem unsupported_le
    (law : (fun z => z.1.1) <$> X.retained J A q₂ =ᵈ X.onlineOriginal J A)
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
  ((fun z => z.1.1) <$> X.retained J A q₂ =ᵈ X.onlineOriginal J A) ∧
  ((fun z => (project z.1,z.2)) <$> X.retained J A q₂ = X.onlineRecovery J A q₂) ∧
  (∀ test : Test,
    unsupported X J A R binds test ≤ failure X J A R binds q₂ test ∧
    failure X J A R binds q₂ test ≤ loss X J A q₁ q₂ ν) ∧
  expRuns (X.retained J A q₂) ≤ 1 + (q₂ + M) * ∑ t, ((X.layout.proof t).sizeK' - 1 : ℝ≥0∞) ∧
  ∀ pk, IsQueryBoundP (X.forger A q₂ pk) (fun q => q.isRight = true) s ∧
    IsQueryBoundP (X.reporter A q₂ pk) (fun q => q.isRight = true) s

theorem recover (impl : ∀ k, X.frame.Implements R k)
    (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (hν : NonceBoundT binds ν)
    {ℓ : ℕ} (consistent : ∀ t, (X.layout.proof t).Consistent S)
    (bounded : ∀ t, (X.layout.proof t).Bounded ℓ)
    (sound : X.Sound)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Contract X J A R binds q₁ q₂ s ν := by
  obtain ⟨law,fail,cost⟩ := X.jointRecovery J A q₂ binds ν hν consistent bounded
    sound s hs q₁ hq₁ hq₂
  refine ⟨law,X.retained_extractor J A q₂,fun test =>
    ⟨unsupported_le X J A R binds q₂ law test,?_⟩,cost,X.issuer_calls A q₂ s hs⟩
  refine (prEvent_mono_of_support _ _ _ ?_).trans fail
  rintro z hz ⟨⟨acc,_⟩,missing⟩
  exact ⟨acc,fun good => missing
    (X.of_certified J R binds impl shape sound acc (X.source_signed J A q₂ q₁ hq₁ hz) good)⟩

end Socket.Credential.Mixed

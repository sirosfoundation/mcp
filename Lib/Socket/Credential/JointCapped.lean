-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.TraceLimit
import Socket.Credential.LimitedClients
import Socket.Credential.JointPublic

/-! # Retained recovery with a hard limit on complete runs
One call is reserved for the original. The extractor and the public
clients drop only the sibling data on overflow. A single tail allowance
covers both changes. This is a query bound, not a local work bound.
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


open Socket.FirstAccepting.RunLimit
variable (n : ℕ)

noncomputable def cappedRetained :
    ProbComp (((I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) ×
      ExtOut Out Proof) × ℕ) := do
  let k ← J.keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (J.offer X.frame.enc X.frame.admits k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let nonce ← $ᵗ Nonce
  (fun r => (((k, log, nonce, Trace.fromLive σ S r.1.1),r.1.2),r.2)) <$>
    Trace.cappedReplay S X.slots q₂ n (phase2Prover A st σ nonce)

theorem cappedRetained_law :
    X.cappedRetained J A q₂ n =ᵈ keepOriginal (n+1) <$> X.retained J A q₂ := by
  simp only [cappedRetained,retained,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  rintro ⟨st,σ,log⟩
  apply EvalDistEq.bind_right
  intro nonce
  refine EvalDistEq.trans ((Trace.capped_law S X.slots q₂ n (phase2Prover A st σ nonce)).map _) ?_
  rw [Functor.map_map]
  refine EvalDistEq.of_forall_prEvent_eq fun pred => ?_
  rw [prEvent_map,prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z _ => ?_
  dsimp only [Function.comp_apply,keepOriginal]
  split <;> rfl

theorem cappedRetained_original
    (hq₂ : ∀ st nonce, IsQueryBoundP (A.phase2 st nonce) (· matches .inr _) q₂) :
    (fun z => z.1.1) <$> X.cappedRetained J A q₂ n =ᵈ X.original J A := by
  refine EvalDistEq.trans ((X.cappedRetained_law J A q₂ n).map _) ?_
  rw [Functor.map_map]
  refine EvalDistEq.trans ?_ (X.retained_original J A q₂ hq₂)
  refine EvalDistEq.of_forall_prEvent_eq fun pred => ?_
  rw [prEvent_map,prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z _ => ?_
  dsimp only [Function.comp_apply,keepOriginal]
  split <;> rfl

theorem cappedRetained_cost : ∀ z ∈ support (X.cappedRetained J A q₂ n), z.2 ≤ n+1 := by
  rw [support_eq_of_evalDistEq (X.cappedRetained_law J A q₂ n),support_map]
  rintro _ ⟨z,_,rfl⟩
  simp only [keepOriginal]
  split <;> simp_all only [not_lt,le_refl]

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg] [Fintype Nonce]

theorem jointCapped (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.cappedRetained J A q₂ n =ᵈ X.original J A) ∧
    Pr{let z ← X.cappedRetained J A q₂ n}[X.Accepted binds z.1.1 ∧ ¬ X.Certified binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + (X.limitedReductions J A q₂ (n+1) +
          (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support (X.cappedRetained J A q₂ n), z.2 ≤ n+1) := by
  refine ⟨X.cappedRetained_original J A q₂ n hq₂,?_,X.cappedRetained_cost J A q₂ n⟩
  have tail := (count_tail (X.retained J A q₂) (n+1) (by omega)).trans
    (ENNReal.div_le_div_right (X.retained_cost J A q₂ hd) _)
  have miss := X.limitedMiss_le J A q₂ (n+1) binds sound q₁ hq₁
  rw [(X.limitedRun_law J A q₂ (n+1)).prEvent_eq,← X.retained_extractor J A q₂,
    prEvent_map,prEvent_map] at miss
  rw [(X.cappedRetained_law J A q₂ n).prEvent_eq,prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _ _ ?_)
    ((prEvent_or_le _ _ _).trans (add_le_add (X.retained_missing J A q₂ binds ν hν hd hκ q₁ hq₁ hq₂)
      ((prEvent_or_le _ _ _).trans (add_le_add miss tail))))
  rintro z hz h
  by_cases over : n+1 < z.2
  · exact Or.inr (Or.inr over)
  simp only [keepOriginal,truncate,ite_eq_right over] at h ⊢
  obtain ⟨accepted,missing⟩ := h
  by_cases compatible : X.Compatible binds z.1
  · right
    left
    refine ⟨compatible,fun record => missing ⟨compatible,record,?_⟩⟩
    exact fun _ _ h => X.retained_agrees J A q₂ hz h
  · exact Or.inl ⟨accepted,compatible⟩

theorem jointPublicCapped (R : X.frame.PublicRelation)
    (impl : ∀ k, X.frame.Implements R k) (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.cappedRetained J A q₂ n =ᵈ X.original J A) ∧
    Pr{let z ← X.cappedRetained J A q₂ n}[X.Accepted binds z.1.1 ∧ ¬ X.PublicExplanation R z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + (X.limitedReductions J A q₂ (n+1) +
          (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support (X.cappedRetained J A q₂ n), z.2 ≤ n+1) := by
  obtain ⟨marginal,fail,cost⟩ := X.jointCapped J A q₂ n binds ν hν hd hκ sound q₁ hq₁ hq₂
  exact ⟨marginal,(prEvent_mono _ _ _ (fun _ h =>
    ⟨h.1,fun c => h.2 (X.certified_explains R sound impl shape binds c)⟩)).trans fail,cost⟩

end Socket.Credential.Pair

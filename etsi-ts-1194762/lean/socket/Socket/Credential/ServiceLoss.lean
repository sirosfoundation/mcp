-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ServiceTrace

/-! # Replay and record selection for a general exposure history

The only pre-nonce resource needed here is a bound on the number of
populated cells. No independence between the history, key, entitled log
or the final prover state is needed. -/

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

variable [Fintype Nonce]
private theorem averagePhase {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : β → Prop) (q : γ → Prop)
    (c : ℝ≥0∞) (h : ∀ a ∈ support mx,
      Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y] + c) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[q y] + c := by
  simpa using prEvent_bind_le_add3 mx f g g p q (fun _ => False) c
    (fun a ha => by simpa using h a ha)


open Classical in
theorem incompatible
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (q : ℕ) (size : ∀ z ∈ support Q, CacheSize z.2.2.2.1 q)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← keep X A Q q₂}[X.Accepted binds z.1.2.1 ∧ ¬ X.Compatible binds z.1.2] ≤
      (q * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal := by
  unfold keep
  refine prEvent_bind_le_of_support _ _ _ fun z hz => ?_
  have h := size z hz
  obtain ⟨k,b,st,σ,log⟩ := z
  let hit : Nonce → ProbComp Bool := fun n => pure (decide (NonceHit S binds σ n))
  have small : Pr{let r ← (($ᵗ Nonce) >>= hit)}[r = true] ≤
      (q * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce := by
    refine le_trans (le_of_eq ?_) (prEvent_nonceHit_le S binds ν hν σ q h)
    simp [hit]
  refine le_trans ?_ (add_le_add small le_rfl)
  refine averagePhase _ _ _ _ _ _ fun n _ => ?_
  rw [prEvent_map]
  exact X.phase2_missing A q₂ binds hd hκ hq₂ k log st σ n

variable [Field F] [AddCommGroup G] [Module F G]

theorem decompose (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (q : ℕ) (size : ∀ z ∈ support Q, CacheSize z.2.2.2.1 q)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← keep X A Q q₂}[X.Accepted binds z.1.2.1 ∧ ¬ X.Certified binds z.1.2] ≤
      (q * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let z ← outputs X A Q q₂}[X.Miss binds z.1] := by
  rw [← to_outputs,prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _ _ ?_)
    ((prEvent_or_le _ _ _).trans (add_le_add
      (incompatible X A Q q₂ binds ν hν hd hκ q size hq₂) le_rfl))
  rintro z hz ⟨accepted,missing⟩
  by_cases hit : X.Compatible binds z.1.2
  · exact Or.inr ⟨hit,fun r => missing ⟨hit,r,fun _ _ h => agrees X A Q q₂ hz h⟩⟩
  · exact Or.inl ⟨accepted,hit⟩

end Socket.Credential.Pair.Service

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Retained

/-! # First-accepting failure on the original, including rejected prefixes

Charge a pre-nonce hit once. On every other prefix a compatible result
must be accepted with the very same verifier answers that the original
game observes. This is a joint bound, with no conditioning on success.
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


open FirstAccepting

private theorem missing {α : Type} (run : ProbComp α) (accept valid checked : α → Prop)
    {loss : ℝ≥0∞}
    (h : Pr{let z ← run}[accept z] ≤ loss + Pr{let z ← run}[checked z])
    (sound : ∀ z ∈ support run, checked z → accept z ∧ valid z) :
    Pr{let z ← run}[accept z ∧ ¬ valid z] ≤ loss := by
  have success := prEvent_mono_of_support run checked (fun z => accept z ∧ valid z) sound
  have finite : Pr{let z ← run}[accept z ∧ valid z] ≠ ⊤ := prEvent_ne_top _
  refine (ENNReal.add_le_add_iff_left finite).mp ?_
  rw [← prEvent_eq_prEvent_and_add_prEvent_and_not run accept valid, add_comm]
  exact h.trans (add_le_add le_rfl success)


private theorem average {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : β → Prop) (q : γ → Prop)
    (c : ℝ≥0∞) (h : ∀ a ∈ support mx,
      Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y] + c) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[q y] + c := by
  simpa using prEvent_bind_le_add3 mx f g g p q (fun _ => False) c
    (fun a ha => by simpa using h a ha)

omit [SampleableType Nonce] in
open Classical in
theorem phase2_missing (binds : ∀ i, Stmt i → Nonce → Prop)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)
    (k : I.Key) (log : List (Fin L → Msg)) (st : A.St) (σ : Cache H Chal) (n : Nonce) :
    Pr{let r ← Trace.replay S X.slots q₂ (phase2Prover A st σ n)}[
      X.Accepted binds (k,log,n,Trace.fromLive σ S r.1.1) ∧
        ¬ X.Candidate binds (fun _ => True) k n r.1.2] ≤
      Pr{let b ← (pure (decide (NonceHit S binds σ n)) : ProbComp Bool)}[b = true] +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal := by
  by_cases hit : NonceHit S binds σ n
  · exact (prEvent_le_one _).trans (by simp [hit])
  have bound := X.phase2_le_candidate binds hd hκ A q₂ hq₂ (fun _ => True) k st σ n
  have law := Trace.original_law S X.slots σ (A.phase2 st n) q₂
    (isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n))
  rw [← law.prEvent_eq,prEvent_map, ← Trace.forget_law,prEvent_map] at bound
  simp only [and_true] at bound
  refine missing _ _ _ _ bound ?_
  rintro r hr h
  refine ⟨?_,h⟩
  obtain ⟨o,π,hout,_,⟨pk,req,_⟩,_⟩ := h
  obtain ⟨same,ok⟩ := Trace.same_original S X.slots q₂ _ hr hout
  have fresh (i : Fin (P+1)) : σ (S.hashOf i o) = none := by
    by_contra bad
    exact hit ⟨i,_,Option.isSome_iff_ne_none.mpr bad,_,_,rfl,req i⟩
  have eq : Trace.fromLive σ S r.1.1 = (o,r.1.1.2) := by
    refine Prod.ext same ?_
    funext i
    simp [Trace.fromLive,Trace.adjust,same,fresh]
  rw [eq]
  exact ⟨ok,pk,req⟩

theorem retained_missing [Fintype Nonce]
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.retained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.Compatible binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal := by
  refine le_trans ?_ (add_le_add (X.prior_le J A binds ν hν q₁ hq₁) le_rfl)
  unfold retained prior
  refine average _ _ _ _ _ _ fun k _ => ?_
  refine average _ _ _ _ _ _ fun x _ => ?_
  obtain ⟨st,σ,log⟩ := x
  dsimp only
  refine average _ _ _ _ _ _ fun n _ => ?_
  rw [prEvent_map]
  exact X.phase2_missing A q₂ binds hd hκ hq₂ k log st σ n

end Socket.Credential.Pair

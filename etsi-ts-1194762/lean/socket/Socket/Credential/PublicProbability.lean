-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Miss
import Socket.Credential.PublicRecovery

/-! # The public committed-disclosure witness in the pair experiment

The first bound concerns the actual successful extraction candidates.
The second compares the original experiment to public recovery while
retaining an arbitrary test of the issuer, log, nonce, and original output.
The original experiment and the extractor are not conditioned on success. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  [Field F] [AddCommGroup G] [Module F G]

/-- At nonzero Y₁ the reduction returning the two actual openings wins
the distinct-message binding test with exactly the same probability. -/
theorem pedAdv_eq_messageBinding (pg : PedGens G) (nonzero : pg.Y1 ≠ 0)
    (r : ProbComp (Option ((F × F) × (F × F)))) :
    pedAdv pg r =
    Pr{let x ← r}[∃ a c, x = some (a,c) ∧ a.1 ≠ c.1 ∧
      a.1 • pg.Y0 + a.2 • pg.Y1 = c.1 • pg.Y0 + c.2 • pg.Y1] := by
  have eq (a c : F × F) : PedRel pg a c ↔ a.1 ≠ c.1 ∧
      a.1 • pg.Y0 + a.2 • pg.Y1 = c.1 • pg.Y0 + c.2 • pg.Y1 := by
    rw [PedRel, sub_smul, sub_smul, sub_add_sub_comm, sub_eq_zero]
    constructor
    · rintro ⟨diff, same⟩
      exact ⟨Frame.different_messages nonzero (a := a) (c := c) rfl same diff, same⟩
    · rintro ⟨diff, same⟩
      exact ⟨fun h => diff (congrArg Prod.fst h), same⟩
  simp only [pedAdv, eq]

variable (X : Pair I G Msg S)

/-- Successful recovery includes the actual witness map on this pair
and the exact same log. A different original cannot serve as its witness. -/
def HasPublicRecord (R : X.frame.PublicRelation) (log : List (Fin L → Msg))
    (r : ExtOut Out Proof) : Prop :=
  ∃ o π, r = some (o,π) ∧ X.frame.PublicReturn R o (X.core o (π 0)) (X.read o π) log

variable {Nonce R₁ R₂ : Type}

theorem candidate_public (R : X.frame.PublicRelation) (sound : X.Sound)
    (impl : ∀ k, X.frame.Implements R k)
    (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop) (test : Out → Prop)
    (k : I.Key) (log : List (Fin L → Msg)) (n : Nonce) (r : ExtOut Out Proof)
    (hit : X.Candidate binds test k n r) (ret : X.HasRecord k log r) :
    X.HasPublicRecord R log r := by
  obtain ⟨o, π, orig, ok, ⟨key, _, _⟩, _⟩ := hit
  obtain ⟨o', π', orig', h⟩ := ret
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (orig.symm.trans orig'))
  exact ⟨o, π, orig, X.publicOfReturned R sound k o π log (impl k) (shape o ok) ok key h⟩

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal]
  [SampleableType Chal] [SampleableType Nonce] [Inhabited Msg]
variable (J : Issuance I R₁ R₂) (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)
  (q₂ : ℕ)

/-- No extra loss for assembling the public witness on a compatible
candidate, including when a predicate is imposed on the retained run. -/
theorem publicMiss_le (R : X.frame.PublicRelation) (sound : X.Sound)
    (impl : ∀ k, X.frame.Implements R k)
    (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop) (test : I.Key → List (Fin L → Msg) → Nonce → Out → Prop)
    (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← X.recovery J A q₂}[
      X.Candidate binds (test z.1.1 z.1.2.1 z.1.2.2.1) z.1.1 z.1.2.2.1 z.1.2.2.2 ∧
      ¬ X.HasPublicRecord R z.1.2.1 z.1.2.2.2] ≤ X.reductions J A q₂ := by
  refine le_trans (prEvent_mono _ _ _ ?_) (X.miss_le J A q₂ binds sound q₁ hq₁)
  rintro z ⟨hit, miss⟩
  refine ⟨?_, fun ret => miss (X.candidate_public R sound impl shape binds _ _ _ _ _ hit ret)⟩
  obtain ⟨o, π, orig, ok, ⟨key, request, _⟩, pairs⟩ := hit
  exact ⟨o, π, orig, ok, ⟨key, request, trivial⟩, pairs⟩

/-- A comparison of two unconditioned probabilities, for *any* common
test on the retained original. This does not assert a stopping time. -/
theorem accept_le_public [Fintype Nonce]
    (R : X.frame.PublicRelation) (sound : X.Sound)
    (impl : ∀ k, X.frame.Implements R k)
    (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop) (test : I.Key → List (Fin L → Msg) → Nonce → Out → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.original J A}[S.accepts z.2.2.2.1 z.2.2.2.2 = true ∧
      X.frame.pkOf z.2.2.2.1 = I.pk z.1 ∧ (∀ i, binds i (S.stmt i z.2.2.2.1) z.2.2.1) ∧
      test z.1 z.2.1 z.2.2.1 z.2.2.2.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        X.reductions J A q₂ +
        Pr{let z ← X.recovery J A q₂}[
          X.Candidate binds (test z.1.1 z.1.2.1 z.1.2.2.1) z.1.1 z.1.2.2.1 z.1.2.2.2 ∧
          X.HasPublicRecord R z.1.2.1 z.1.2.2.2] := by
  refine le_trans (X.accept_le_candidate J test binds hd hκ A q₂ hq₂) ?_
  rw [add_assoc (_ + _) (X.reductions J A q₂)]
  refine add_le_add (add_le_add (X.prior_le J A binds ν hν q₁ hq₁) le_rfl) ?_
  refine le_trans (prEvent_mono _ _ _ ?_) ((prEvent_or_le _ _ _).trans
    (add_le_add (X.publicMiss_le J A q₂ R sound impl shape binds test q₁ hq₁) le_rfl))
  intro z hit
  by_cases ret : X.HasPublicRecord R z.1.2.1 z.1.2.2.2
  · exact Or.inr ⟨hit, ret⟩
  · exact Or.inl ⟨hit, ret⟩

end Socket.Credential.Pair

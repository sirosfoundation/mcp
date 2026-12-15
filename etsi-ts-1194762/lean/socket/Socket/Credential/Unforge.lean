-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Miss

/-! # Signature-independent unforgeability with one successful raw record

One phase of issuance precedes the nonce. Authentication of an extracted
vector comes from the core contract. Matching an issuance is a conclusion
of the reduction, with a separate collision term for raw disclosures.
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

def Win (binds : ∀ i, Stmt i → Nonce → Prop)
    (z : I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) : Prop :=
  S.accepts z.2.2.2.1 z.2.2.2.2 = true ∧ X.frame.pkOf z.2.2.2.1 = I.pk z.1 ∧
  (∀ i, binds i (S.stmt i z.2.2.2.1) z.2.2.1) ∧
  ¬ ∃ M ∈ z.2.1, X.frame.Satisfies M z.2.2.2.1

theorem unforge (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.original J A}[X.Win binds z] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + X.reductions J A q₂ ∧
    expRuns (X.recovery J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  refine ⟨?_,X.recovery_cost J hd A q₂⟩
  let test (_ : I.Key) (log : List (Fin L → Msg)) (_ : Nonce) (o : Out) :=
    ¬ ∃ M ∈ log, X.frame.Satisfies M o
  have hits := X.prior_le J A binds ν hν q₁ hq₁
  refine (X.accept_le_candidate J test binds hd hκ A q₂ hq₂).trans
    (add_le_add (add_le_add hits le_rfl) ?_)
  refine le_trans (prEvent_mono _ _ _ ?_) (X.miss_le J A q₂ binds sound q₁ hq₁)
  rintro z ⟨o,π,h,ok,⟨pk,req,no⟩,pairs⟩
  refine ⟨⟨o,π,h,ok,⟨pk,req,trivial⟩,pairs⟩,?_⟩
  rintro ⟨o',π',h',v,M,_,_,mem,_,sat,_⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
  exact no ⟨M,mem,sat⟩

end Socket.Credential.Pair

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyNative
import Socket.Credential.OnlinePublic

/-! Quantitative composition with a live fresh signer. The old core and
its security are absent. An installation projects compatible pairs to
the native family, and connects ordered commitments and issuance policy. -/

namespace Socket.Credential.Blocks
open OracleComp OracleSpec ENNReal Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  [Field F] [AddCommGroup G] [Module F G] (X : Pair I G Msg S)

def MemberChecks : Prop :=
  ∀ (i : Fin P) o b, S.ok o = true →
    CompatPair (S.fs i.succ) (X.slots i.succ) (S.stmt i.succ o) (S.proof i.succ o) b →
    (X.frame.meaning i).Holds X.frame.pg (X.frame.statement i o) (X.plugin i o b)

structure Wiring : Prop where
  keys : ∀ o, S.ok o = true → X.frame.Wired o
  policy : ∀ M, X.frame.admits M → ∀ o, S.ok o = true → X.frame.Linked M o

theorem install (a : PairCore X) (b : MemberChecks X) (g : Wiring X) :
    X.Sound := ⟨a.domain,g.keys,a.core,b,g.policy⟩

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)
variable [Inhabited Msg] [Fintype Nonce] [DecidableEq F] [DecidableEq G] [DecidableEq Msg]
variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
include hs

theorem online (R : X.frame.PublicRelation)
    (impl : ∀ k, X.frame.Implements R k) (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (a : PairCore X) (b : MemberChecks X) (g : Wiring X) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.onlineRetained J A q₂ =ᵈ X.onlineOriginal J A) ∧
    Pr{let z ← X.onlineRetained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.PublicExplanation R z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + X.onlineScans J A q₂ ∧
    expRuns (X.onlineRetained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  exact X.onlineJointPublic J A q₂ s hs R impl shape binds ν hν hd hκ
    (install X a b g) q₁ hq₁ hq₂

end Socket.Credential.Blocks

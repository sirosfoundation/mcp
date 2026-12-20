-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ServiceSignature

/-! # Entitled attribution after a separate bounded service

Use the installed core, a credential-independent family certificate and
the installation's wiring. The new premise concerns only the distribution
of the state and table returned by the service before the verifier nonce.
The issuer advantage uses one public client within the original signing
cap. Binding and predicate reports run the enlarged real experiment.
-/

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
  (J : FreshSigner I R₁ R₂ T)
  (real : I.Key → A.St → Cache H Chal → ProbComp (B × A.St × Cache H Chal))
  (ideal : I.Public → A.St → Cache H Chal → ProbComp (A.St × Cache H Chal))
  (q₂ : ℕ)

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]
    [DecidableEq F] [DecidableEq G] [Fintype Nonce]
local notation "Q" => start X A J real

theorem attribution (R : X.frame.PublicRelation)
    (impl : ∀ k, X.frame.Implements R k) (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (core : Blocks.PairCore X) (family : Blocks.MemberChecks X) (wiring : Blocks.Wiring X)
    (injective : Function.Injective X.frame.enc) (total : ∀ k d b, ¬ I.failed k d b)
    (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (q : ℕ) (size : ∀ z ∈ support (Q), CacheSize z.2.2.2.1 q)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)
    (fee : I.Key → B → ℝ≥0∞)
    (compare : ∀ k st σ, CacheSize σ q₁ →
      Session.tv (Prod.snd <$> real k st σ) (ideal (I.pk k) st σ) ≤
        Session.average (real k st σ) (fun z => fee k z.1)) :
    Pr{let z ← keep X A (Q) q₂}[X.Accepted binds z.1.2.1 ∧
      ¬ (X.PublicExplanation R z.1.2 ∧ ReplayRecord.Recovered X J R z.1.2)] ≤
      (q * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        (onlineForge J (send X A ideal q₂) + Session.average (Q) (fun z => fee z.1 z.2.1) +
          localLoss X A (Q) q₂) := by
  refine (recovery X A (Q) q₂ J R impl shape binds ν hν hd hκ core family wiring
    injective total (fun _ hz => issued X A J real hz) q size hq₂).trans ?_
  exact add_le_add le_rfl (add_le_add
    (signature X A J real ideal q₂ s hs q₁ hq₁ fee compare) le_rfl)

end Socket.Credential.Pair.Service

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9CredentialReductions
import Socket.Credential.BbsPublic
import Socket.Credential.JointPublic

/-! # Public BBS relation at the existing first-accepting reduction sum

When the layout is disjoint and duplicate-free as specified by SetLayout,
the same original yields the public pairing witness and all public plugin
predicates. The implication needs only bilinearity. It retains the algebraic
BBS signature convention, including a possible zero response scalar. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Bbs
open Star FirstAccepting


variable {F G Msg H Chal Out : Type} {L P : ℕ}
  [Field F] [AddCommGroup G] [Module F G]
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
  (X : PairSocket F G L P S I)

variable (enc : Msg → F) (admitRaw : (Fin L → Msg) → Prop)
  (disclosed : Out → List (Fin L × Msg))


local notation "Y" => adapter X enc admitRaw disclosed

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
    {Nonce : Type} [SampleableType Nonce]
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L)


variable [Inhabited Msg] [DecidableEq Msg] [DecidableEq F]

local notation "J" => issuance X
local notation "B" => B_FA X enc admitRaw A

variable {G₂ GT : Type} [AddCommGroup G₂] [Module F G₂] [AddCommGroup GT] [Module F GT]
  (pair : G →ₗ[F] G₂ →ₗ[F] GT) (base : G₂) (point : I.PK → G₂)
  (Φ : (p : Fin P) → Stmt p.succ → List F → (X.meaning p).Wit → Prop)

local notation "Public" => publicRelation pair base X enc admitRaw disclosed point Φ

theorem jointPublic_B_FA [Fintype Nonce]
    (key : ∀ k, point (I.pk k) = I.sk k • base)
    (localProof : ∀ p s ops w, (X.meaning p).iss s (ops.map Prod.fst) →
      (X.meaning p).rel s ops w → Φ p s (ops.map Prod.fst) w)
    (layout : ∀ o, S.ok o = true → (Y).frame.SetLayout o)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X)
    (hiss : IssLink X enc admitRaw) (q₁ q₂ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (Y).retained J A q₂ =ᵈ (Y).original J A) ∧
    Pr{let z ← (Y).retained J A q₂}[(Y).Accepted binds z.1.1 ∧ ¬ ((Y).Certified binds z.1 ∧ (Y).PublicExplanation Public z.1)] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + B q₂ disclosed ∧
    expRuns ((Y).retained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  obtain ⟨marginal,fail,cost⟩ := jointRecovery_B_FA X enc admitRaw disclosed binds A ν hν hd hκ
    hcore hplug hwired hdisc hdom hiss q₁ q₂ hq₁ hq₂
  have hs := sound X enc admitRaw disclosed hcore hplug hwired hdisc hdom hiss
  have impl := fun k => publicImplements pair base X enc admitRaw disclosed point Φ k (key k) localProof
  refine ⟨marginal,le_trans (prEvent_mono _ _ _ ?_) fail,cost⟩
  exact fun _ h => ⟨h.1,fun c => h.2 ⟨c,(Y).certified_explains Public hs impl layout binds c⟩⟩

end Socket.Credential.Bbs

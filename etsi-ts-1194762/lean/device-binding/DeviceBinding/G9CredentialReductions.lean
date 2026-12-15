-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9CredentialFrame
import Socket.Credential.JointRecovery

/-! # Specialize the retained trace with the original five BBS reductions

Use the established first-accepting reductions directly. No equality
between a generic and a concrete sum of advantages is assumed. -/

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

omit [Inhabited Msg] [DecidableEq Msg] [DecidableEq F] in
theorem same_recovery (q₂ : ℕ) :
    (Y).recovery J A q₂ = FirstAccepting.recovery X enc admitRaw A q₂ := rfl

theorem miss_le_B_FA
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X)
    (hiss : IssLink X enc admitRaw) (q₁ q₂ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← (Y).recovery J A q₂}[(Y).Miss binds z.1] ≤ B q₂ disclosed := by
  let R := FirstAccepting.recovery X enc admitRaw A q₂
  let valid := RecoveryEvent X enc admitRaw binds disclosed
  have candidate := candidate_le_checked X enc admitRaw binds disclosed hcore hplug hwired hdisc
    hdom hiss A q₁ q₂
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
  rw [same_recovery]
  refine le_trans (prEvent_mono R _ (fun z =>
    Candidate X binds z.1.1 z.1.2.2.1 z.1.2.2.2 ∧ ¬ valid z.1) ?_) ?_
  · rintro z ⟨⟨o,π,hout,ok,⟨pk,n,-⟩,pairs⟩,miss⟩
    refine ⟨⟨o,π,hout,ok,⟨pk,n⟩,pairs⟩,?_⟩
    rintro ⟨o',π',h',ok',pk',_,_,checked⟩
    exact miss ⟨o',π',h',(checked_iff X enc admitRaw disclosed hwired hdom _ _ o' π' ok' pk').mp checked⟩
  · have eq : Pr{let z ← R}[valid z.1] =
        Pr{let z ← R}[Candidate X binds z.1.1 z.1.2.2.1 z.1.2.2.2 ∧ valid z.1] := by
      refine prEvent_congr_of_support _ _ _ fun z _ => ⟨fun h => ⟨?_,h⟩,And.right⟩
      obtain ⟨o,π,hout,ok,pk,n,pairs,_⟩ := h
      exact ⟨o,π,hout,ok,⟨pk,n⟩,pairs⟩
    have fin : Pr{let z ← R}[valid z.1] ≠ ⊤ := prEvent_ne_top _
    refine (ENNReal.add_le_add_iff_left fin).mp ?_
    conv_lhs => rw [eq,← prEvent_eq_prEvent_and_add_prEvent_and_not]
    exact candidate

theorem jointRecovery_B_FA [Fintype Nonce]
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X)
    (hiss : IssLink X enc admitRaw) (q₁ q₂ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (Y).retained J A q₂ =ᵈ (Y).original J A) ∧
    Pr{let z ← (Y).retained J A q₂}[(Y).Accepted binds z.1.1 ∧ ¬ (Y).Certified binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + B q₂ disclosed ∧
    expRuns ((Y).retained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  exact ⟨(Y).retained_original J A q₂ hq₂,
    ((Y).retained_decompose J A q₂ binds ν hν hd hκ q₁ hq₁ hq₂).trans
      (add_le_add le_rfl (miss_le_B_FA X enc admitRaw disclosed binds A hcore hplug hwired hdisc
        hdom hiss q₁ q₂ hq₁)),
    (Y).retained_cost J A q₂ hd⟩

end Socket.Credential.Bbs

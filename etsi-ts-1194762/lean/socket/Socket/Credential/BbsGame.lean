-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Bbs
import Socket.Credential.Unforge

/-! # The existing BBS game instantiated without any new hypotheses

The acceptance and unforgeability events are exactly the old ones.
The named reduction clients and the complete-run count refer to
first-accepting extraction, not to the former sibling search. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Bbs
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ}
  [Field F] [AddCommGroup G] [Module F G]
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
  (X : PairSocket F G L P S I)

variable (enc : Msg → F) (admitRaw : (Fin L → Msg) → Prop)
  (disclosed : Out → List (Fin L × Msg))


local notation "Y" => adapter X enc admitRaw disclosed

def issuance : Issuance (scheme X) G F where
  keyGen := I.keyGen
  sign k _ := I.sign k

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
    {Nonce : Type} [SampleableType Nonce]
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L)

omit [Fintype Chal] [Inhabited Chal] in
theorem sameGame :
    adv (unforgeExp X enc admitRaw binds disclosed A) =
      Pr{let z ← (Y).original (issuance X) A}[(Y).Win binds z] := by
  classical
  have eq : unforgeExp X enc admitRaw binds disclosed A =
      (fun z => decide ((Y).Win binds z)) <$> (Y).original (issuance X) A := by
    simp only [unforgeExp, Pair.original, game2, map_bind, map_pure]
    refine bind_congr fun k => ?_
    refine bind_congr fun ⟨st,σ,log⟩ => ?_
    refine bind_congr fun n => ?_
    refine bind_congr fun ⟨o,σ'⟩ => ?_
    refine bind_congr fun ⟨ω,_⟩ => ?_
    apply congrArg pure
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Iff.rfl
  rw [eq,adv,prEvent_map]
  simp

theorem firstAcceptingUnforge [Fintype Nonce] [Inhabited Msg]
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X)
    (hiss : IssLink X enc admitRaw) (q₁ q₂ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (unforgeExp X enc admitRaw binds disclosed A) ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        (Y).reductions (issuance X) A q₂ ∧
    expRuns ((Y).recovery (issuance X) A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  rw [sameGame]
  exact (Y).unforge (issuance X) A q₂ binds ν hν hd hκ
    (sound X enc admitRaw disclosed hcore hplug hwired hdisc hdom hiss) q₁ hq₁ hq₂

end Socket.Credential.Bbs

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Main

/-!
# P1.23 (U) Unforgeability: the theorem

* `stepB`: `Pr[fullExtract is good] ≤ adv(rForge) + adv(rKey) + adv(rRel) + adv(rColl) +
  Σ_p adv(rBrk p)`;
* `stepC`: `Pr[badExp] ≤ q₁·(Σ_i ν_i)/|Nonce|`;
* **`unforge : unforgeStatement X enc issOK binds ν disclosed d ℓ`** (with `stepA`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- **A good extraction is paid for by the named reductions.** -/
theorem stepB [DecidableEq Msg] [Inhabited Msg] [DecidableEq F] (X : PairSocket F G L P S I)
    (enc : Msg → F) (issOK : (Fin L → Msg) → Prop) (disclosed : Out → List (Fin L × Msg))
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X) (hiss : IssLink X enc issOK)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ q₂ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← fullExtract X enc issOK A q₂}[GoodE X enc disclosed z.1 z.2.1 z.2.2] ≤
      adv (forgeExp I X.sg (rForge (Nonce := Nonce) X enc issOK A q₂)) +
      adv (keyExp I (rKey (Nonce := Nonce) X enc issOK A q₂)) +
      adv (relExp (allGens X.sg X.pg) (rRel (Nonce := Nonce) X enc issOK A q₂)) +
      adv (collExp enc (rColl (Nonce := Nonce) X enc issOK disclosed A q₂)) +
      ∑ p, adv (brkExp X p (rBrk (Nonce := Nonce) X enc issOK A q₂ p)) := by
  rw [adv_forge, adv_key, adv_rel, adv_coll]
  simp only [adv_brk]
  refine (prEvent_mono_of_support _ _ _ fun z hz hg => win_cases X enc issOK disclosed hcore hplug
    hwired hdisc hdom hiss z.1 z.2.1 z.2.2 (fullExtract_log X enc issOK A q₁ q₂ hq₁ z hz)
      hg).trans ?_
  rw [add_assoc, add_assoc, add_assoc]
  refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
  refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
  refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
  exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] in
/-- **The nonce term.** -/
theorem stepC [Fintype Nonce] (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop) (ν : Fin (P + 1) → ℕ)
    (hν : NonceBound binds ν) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let b ← badExp (S := S) enc issOK binds A}[b = true] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce := by
  unfold badExp
  refine prEvent_bind_le_of_support _ _ _ fun k _ => ?_
  refine prEvent_bind_le_of_support _ _ _ fun x hx => ?_
  obtain ⟨st, σ, log⟩ := x
  obtain ⟨⟨l, hl, hlσ⟩, -⟩ := phase1_inv _ _ q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ _))
    _ _ [] (by simp) _ hx
  refine le_trans (le_of_eq ?_) (prEvent_nonceHit_le S binds ν hν σ q₁ ⟨l, by simpa using hl, hlσ⟩)
  simp

/-- **(U) Unforgeability.** -/
theorem unforge [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop) (ν : Fin (P + 1) → ℕ)
    (disclosed : Out → List (Fin L × Msg)) (d ℓ : ℕ) :
    unforgeStatement X enc issOK binds ν disclosed d ℓ := by
  intro hd hκ hcore hplug hwired hdisc hdom hiss hν A q₁ q₂ hq₁ hq₂
  have hA := stepA X enc issOK binds disclosed hd hκ A q₂ hq₂
  have hB := stepB X enc issOK disclosed hcore hplug hwired hdisc hdom hiss A q₁ q₂ hq₁
  have hC := stepC (S := S) enc issOK binds ν hν A q₁ hq₁
  refine hA.trans ((add_le_add (add_le_add hC le_rfl) hB).trans (le_of_eq ?_))
  simp only [add_assoc]

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.UnforgeT.Main

/-!
# P5.7 (U_T₁) Unforgeability with one-round tree plugins: the theorem

* `stepBT`: `Pr[fullExtractT is good] ≤ adv(rForgeT) + adv(rKeyT) + adv(rRelT) + adv(rCollT) +
  Σ_p adv(rBrkT p)`;
* `stepCT`: `Pr[badExpT] ≤ q₁·(Σ_i ν_i)/|Nonce|`;
* **`unforgeTreeOneRound : unforgeTreeOneRoundStatement X enc issOK binds ν disclosed ℓ`**.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- **A good extraction is paid for by the named reductions.** -/
theorem stepBT [DecidableEq Msg] [Inhabited Msg] [DecidableEq F] (X : LayoutSocket F G L P S I)
    (enc : Msg → F) (issOK : (Fin L → Msg) → Prop) (disclosed : Out → List (Fin L × Msg))
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOKT X enc disclosed) (hdom : DomOKT X) (hiss : IssLinkT X enc issOK)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ : ℕ) {q₂ : ℕ} (E : LayoutExtractor X q₂)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← fullExtractT X enc issOK A E}[GoodET X enc disclosed z.1 z.2.1 z.2.2] ≤
      adv (forgeExp I X.sg (rForgeT X enc issOK A E)) +
      adv (keyExp I (rKeyT X enc issOK A E)) +
      adv (relExp (allGens X.sg X.pg) (rRelT X enc issOK A E)) +
      adv (collExp enc (rCollT X enc issOK disclosed A E)) +
      ∑ p, adv (brkExpT X p (rBrkT X enc issOK A E p)) := by
  rw [adv_forgeT, adv_keyT, adv_relT, adv_collT]
  simp only [adv_brkT]
  refine (prEvent_mono_of_support _ _ _ fun z hz hg => win_casesT X enc issOK disclosed hcore
    hplug hwired hdisc hdom hiss z.1 z.2.1 z.2.2
      (fullExtractT_log X enc issOK A q₁ E hq₁ z hz) hg).trans ?_
  rw [add_assoc, add_assoc, add_assoc]
  refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
  refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
  refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
  exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] in
/-- **The nonce term.** -/
theorem stepCT [Fintype Nonce] (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop) (ν : Fin M → ℕ)
    (hν : NonceBoundT binds ν) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let b ← badExpT (S := S) enc issOK binds A}[b = true] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce := by
  unfold badExpT
  refine prEvent_bind_le_of_support _ _ _ fun k _ => ?_
  refine prEvent_bind_le_of_support _ _ _ fun x hx => ?_
  obtain ⟨st, σ, log⟩ := x
  obtain ⟨⟨l, hl, hlσ⟩, -⟩ := phase1_inv _ _ q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ _))
    _ _ [] (by simp) _ hx
  refine le_trans (le_of_eq ?_) (prEvent_nonceHit_le S binds ν hν σ q₁ ⟨l, by simpa using hl, hlσ⟩)
  simp

/-- **(U_T₁) Unforgeability with one-round tree plugins.** -/
theorem unforgeTreeOneRound [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (X : LayoutSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop) (ν : Fin M → ℕ)
    (disclosed : Out → List (Fin L × Msg)) (ℓ : ℕ) :
    unforgeTreeOneRoundStatement X enc issOK binds ν disclosed ℓ := by
  intro hone hcons hbnd hcore hplug hwired hdisc hdom hiss hν q₂
  refine ⟨treeAlg S X.layout q₂, fun Pv _ => treeAlg_cost S X.layout hone hbnd Pv q₂,
    fun A q₁ hq₁ hq₂ => ?_⟩
  have hA := stepAT X enc issOK binds disclosed hone hcons hbnd A q₂ hq₂
  have hB := stepBT X enc issOK disclosed hcore hplug hwired hdisc hdom hiss A q₁
    (treeAlg S X.layout q₂) hq₁
  have hC := stepCT (S := S) enc issOK binds ν hν A q₁ hq₁
  set N := Fintype.card Chal
  by_cases hk : ∀ t, ((X.layout.proof t).need : ℝ≥0∞) / N ≤ (X.layout.proof t).kappa N
  · have hL : ((q₂ + M : ℕ) * ∑ t, (X.layout.proof t).need : ℝ≥0∞) / N ≤
        (q₂ + M) * ∑ t, (X.layout.proof t).kappa N := by
      calc _ = (q₂ + M : ℝ≥0∞) * ∑ t, ((X.layout.proof t).need : ℝ≥0∞) / N := by
            simp only [div_eq_mul_inv, Finset.sum_mul, Nat.cast_add, Nat.cast_sum, mul_assoc]
        _ ≤ _ := by gcongr with t; exact hk t
    refine hA.trans ((add_le_add (add_le_add hC hL) hB).trans (le_of_eq ?_))
    simp only [add_assoc]
  · push Not at hk
    obtain ⟨t, ht⟩ := hk
    have hk1 : 1 ≤ (X.layout.proof t).kappa N :=
      ((X.layout.proof t).need_div_le_kappa (hbnd t) (hone t) N).resolve_left (not_le.mpr ht)
    have hM : (1 : ℝ≥0∞) ≤ q₂ + M := by
      obtain ⟨i, -⟩ := (X.layout.proof t).entry_exists (hbnd t)
      have := i.isLt
      exact_mod_cast (show 1 ≤ q₂ + M by omega)
    calc adv (unforgeExpT X enc issOK binds disclosed A) ≤ 1 := prEvent_le_one _
      _ ≤ (q₂ + M) * (X.layout.proof t).kappa N := one_le_mul hM hk1
      _ ≤ (q₂ + M) * ∑ t, (X.layout.proof t).kappa N := by
          gcongr
          exact Finset.single_le_sum (f := fun t => (X.layout.proof t).kappa N)
            (fun _ _ => zero_le) (Finset.mem_univ t)
      _ ≤ _ := by
          refine le_trans ?_ le_self_add
          refine le_trans ?_ le_self_add
          refine le_trans ?_ le_self_add
          refine le_trans ?_ le_self_add
          refine le_trans ?_ le_self_add
          exact le_add_self

end Socket

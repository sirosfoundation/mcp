-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.UnforgeT.Bound

/-!
# P5.6 (U_T₁) Unforgeability with one-round tree plugins

`unforgeTreeOneRound : unforgeTreeOneRoundStatement X …`, with the tree extractor
`treeAlg S X.layout q₂` (its cost: `treeAlg_cost`). As (U) (`Socket/Proofs/Unforge/Main.lean`,
`Theorem.lean`):
* `stepAT`: `adv(game) ≤ Pr[badExpT] + (q₂+M)·Σ_t need_t/N + Pr[fullExtractT is good]`;
* `stepBT`: a good extraction wins one named reduction (`win_casesT`), so
  `Pr[fullExtractT is good] ≤ Σ adv`;
* `stepCT`: `Pr[badExpT] ≤ q₁·(Σ_i ν_i)/|Nonce|`;
* the loss `(q₂+M)·Σ_t need_t/N` is at most `(q₂+M)·Σ_t κ_t`, unless some `κ_t = 1`, when the
  bound is at least `1` (`need_div_le_kappa`).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

open Classical in
/-- The nonce is bound by the statement of a hash input cached in phase 1. -/
noncomputable def badExpT (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) : ProbComp Bool := do
  let k ← I.keyGen
  let (_, σ, _) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  pure (decide (NonceHit S binds σ n))

open Classical in
/-- **Averaging the bound for one phase 1 and one nonce.** -/
theorem stepAT (X : LayoutSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop) (disclosed : Out → List (Fin L × Msg)) {ℓ : ℕ}
    (hone : ∀ t, (X.layout.proof t).OneRound) (hcons : ∀ t, (X.layout.proof t).Consistent S)
    (hbnd : ∀ t, (X.layout.proof t).Bounded ℓ)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (unforgeExpT X enc issOK binds disclosed A) ≤
      Pr{let b ← badExpT (S := S) enc issOK binds A}[b = true] +
        ((q₂ + M : ℕ) * ∑ t, (X.layout.proof t).need : ℝ≥0∞) / Fintype.card Chal +
        Pr{let z ← fullExtractT X enc issOK A (treeAlg S X.layout q₂)}[
          GoodET X enc disclosed z.1 z.2.1 z.2.2] := by
  unfold adv unforgeExpT badExpT fullExtractT
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun k _ => ?_
  unfold selfExtractKT
  rw [bind_assoc]
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun x _ => ?_
  obtain ⟨st, σ, log⟩ := x
  dsimp only
  rw [bind_assoc]
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun n _ => ?_
  simp only [bind_assoc, pure_bind]
  refine le_trans (le_of_eq ?_)
    (phase2_leT X enc binds disclosed hone hcons hbnd A q₂ hq₂ k st σ log n)
  unfold game2
  refine congrArg _ ?_
  rw [map_bind, map_bind]
  refine bind_congr fun y => ?_
  obtain ⟨o, c⟩ := y
  dsimp only
  rw [map_bind, map_bind]
  refine bind_congr fun y => ?_
  obtain ⟨ω, c'⟩ := y
  simp [WinWT]

omit [DecidableEq Chal] [Fintype Chal] in
/-- Every logged vector of an extraction was accepted by the issuer. -/
theorem fullExtractT_log (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ : ℕ)
    {q₂ : ℕ} (E : LayoutExtractor X q₂)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (z : I.K × List (Fin L → Msg) × ExtOutT X)
    (hz : z ∈ support (fullExtractT X enc issOK A E)) :
    ∀ Mv ∈ z.2.1, issOK Mv := by
  unfold fullExtractT selfExtractKT at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨k, -, w, ⟨x, hx, hw⟩, rfl⟩ := hz
  obtain ⟨st, σ, log⟩ := x
  obtain ⟨n, -, r, -, rfl⟩ := hw
  obtain ⟨-, hlog⟩ := phase1_inv _ _ q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ _))
    _ _ [] (by simp) _ hx
  intro Mv hM
  rcases hlog Mv hM with h | h
  · simp at h
  · by_contra hn
    simp [gameIssue, hn] at h

end Socket

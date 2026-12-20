-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.UnforgeT.Win
import Socket.Proofs.Unforge.Main

/-!
# P5.5 (U_T₁) The bound for one phase 1 and one nonce, and its average

As `Socket/Proofs/Unforge/{Bound, Main}.lean`, with the tree extractor `treeAlg S X.layout q₂`:

`Pr[phase 2 wins] ≤ [the nonce is bound by a cached input] + (q₂+M)·Σ_t need_t/N
                     + Pr[the extraction on phase 2 is good]`

(`phase2_leT`: Step 1, `game2_le_starVerifyRun`, and Step 2, `treeExtractionW`, on
`restrictS S W`); averaged over the key, phase 1 and the nonce (`stepAT`).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- The win condition on the output, for a key, a log and a nonce. -/
def WinWT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop) (disclosed : Out → List (Fin L × Msg))
    (k : I.K) (log : List (Fin L → Msg)) (n : Nonce) (o : Out) : Prop :=
  X.pkOf (S.stmt X.core o) = I.pk k ∧ (∀ i, binds i (S.stmt i o) n) ∧
    ¬ ∃ Mv ∈ log, SatT X enc disclosed Mv o

omit [DecidableEq H] [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
open Classical in
theorem accepts_restrictT (W : Out → Prop) (o : Out) (ω : Fin M → Chal)
    (h : S.accepts o ω = true ∧ W o) : (restrictS S W).accepts o ω = true := by
  obtain ⟨h1, h2⟩ := h
  simp only [StarSetting.accepts, restrictS, Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨h1.1, decide_eq_true h2⟩, h1.2⟩

omit [SampleableType Nonce] in
open Classical in
/-- **The bound for one phase 1 and one nonce.** -/
theorem phase2_leT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop) (disclosed : Out → List (Fin L × Msg)) {ℓ : ℕ}
    (hone : ∀ t, (X.layout.proof t).OneRound) (hcons : ∀ t, (X.layout.proof t).Consistent S)
    (hbnd : ∀ t, (X.layout.proof t).Bounded ℓ)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) (k : I.K) (st : A.St)
    (σ : Cache H Chal) (log : List (Fin L → Msg)) (n : Nonce) :
    Pr{let z ← game2 S σ (A.phase2 st n)}[S.accepts z.1 z.2 = true ∧
        WinWT X enc binds disclosed k log n z.1] ≤
      Pr{let b ← (pure (decide (NonceHit S binds σ n)) : ProbComp Bool)}[b = true] +
        ((q₂ + M : ℕ) * ∑ t, (X.layout.proof t).need : ℝ≥0∞) / Fintype.card Chal +
        Pr{let z ← (extractPhase2T X (treeAlg S X.layout q₂) A st σ n >>= fun r =>
          pure (k, log, r))}[GoodET X enc disclosed z.1 z.2.1 z.2.2] := by
  classical
  set W := WinWT X enc binds disclosed k log n
  set E : Out → (Fin M → Chal) → Prop := fun o ω => S.accepts o ω = true ∧ W o
  have hsplit : Pr{let z ← game2 S σ (A.phase2 st n)}[E z.1 z.2] ≤
      Pr{let z ← game2 S σ (A.phase2 st n)}[E z.1 z.2 ∧ ∀ i, σ (S.hashOf i z.1) = none] +
        Pr{let z ← game2 S σ (A.phase2 st n)}[NonceHit S binds σ n] := by
    refine (prEvent_mono _ _ _ fun z hz => ?_).trans (prEvent_or_le _ _ _)
    by_cases hf : ∀ i, σ (S.hashOf i z.1) = none
    · exact Or.inl ⟨hz, hf⟩
    · right
      push Not at hf
      obtain ⟨i, hi⟩ := hf
      exact ⟨i, _, Option.isSome_iff_ne_none.mpr hi, _, _, rfl, hz.2.2.1 i⟩
  have hbad : Pr{let z ← game2 S σ (A.phase2 st n)}[NonceHit S binds σ n] ≤
      Pr{let b ← (pure (decide (NonceHit S binds σ n)) : ProbComp Bool)}[b = true] := by
    by_cases hN : NonceHit S binds σ n
    · simp only [hN, decide_true]
      simp
    · simp [hN]
  have hfresh := game2_le_starVerifyRun (restrictS S W) σ (A.phase2 st n) E
    (fun o ω h => accepts_restrictT W o ω h)
  have hP := isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n)
  have hX := treeExtractionW S X.layout hone hcons hbnd W (phase2Prover A st σ n) q₂ hP
  have hext : Pr{let r ← (Rewinding.fixedTape.attempt (posRun S (phase2Prover A st σ n) q₂)
        (treeAlg S X.layout q₂))}[∃ o ws, r.1 = some (o, ws) ∧ S.ok o = true ∧ W o ∧
          ∀ t, (X.layout.proof t).Good S o (ws t)] ≤
      Pr{let z ← (extractPhase2T X (treeAlg S X.layout q₂) A st σ n >>= fun r =>
        pure (k, log, r))}[GoodET X enc disclosed z.1 z.2.1 z.2.2] := by
    have e : (extractPhase2T X (treeAlg S X.layout q₂) A st σ n >>= fun r => pure (k, log, r)) =
        (fun z => (k, log, z.1)) <$> Rewinding.fixedTape.attempt
          (posRun S (phase2Prover A st σ n) q₂) (treeAlg S X.layout q₂) := by
      rw [extractPhase2T, bind_map_left, map_eq_bind_pure_comp]
      rfl
    rw [e, Functor.map_map]
    refine prEvent_mono _ _ _ fun r hr => ?_
    obtain ⟨o, ws, h1, h2, ⟨h3, -, h4⟩, h5⟩ := hr
    exact ⟨o, ws, h1, h2, h3, h4, h5⟩
  have e2 : game2 (restrictS S W) σ (A.phase2 st n) = game2 S σ (A.phase2 st n) := rfl
  rw [e2] at hfresh
  have hX' := tsub_le_iff_right.mp hX
  have h1 := hfresh.trans (hX'.trans (add_le_add_left hext _))
  refine hsplit.trans ((add_le_add h1 hbad).trans (le_of_eq ?_))
  rw [add_comm, add_comm (Pr{let z ← (extractPhase2T X (treeAlg S X.layout q₂) A st σ n >>=
    fun r => pure (k, log, r))}[GoodET X enc disclosed z.1 z.2.1 z.2.2]), add_assoc]

end Socket

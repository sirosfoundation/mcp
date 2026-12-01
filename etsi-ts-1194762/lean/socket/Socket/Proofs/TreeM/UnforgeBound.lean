-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.UnforgeT.Theorem

/-!
# Unforgeability from restricted tree extraction

The phase-two bound uses restricted extraction for the win condition of the game.
The nonce and reduction bounds apply to any layout extractor.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type}

section

variable (X : LayoutSocket F G L P S I) {q₂ : ℕ} (E : LayoutExtractor X q₂) (loss : ℝ≥0∞)
variable (hExtract : ∀ (W : Out → Prop) (Pv : OracleComp (ProverSpec H Chal) Out),
  IsQueryBoundP Pv (· matches .inr _) q₂ →
  letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
    UniformAnswerMeasure.ofFiniteNonempty _
  Pr{let b ← starVerifyRun (restrictS S W) Pv}[b = true] - loss ≤
    Pr{let r ← Rewinding.fixedTape.attempt (posRun S Pv q₂) E}[∃ o ws,
      r.1 = some (o, ws) ∧ S.ok o = true ∧ W o ∧ ∀ t, (X.layout.proof t).Good S o (ws t)])

include hExtract

open Classical in
/-- The win probability conditioned on a fixed key, first phase, and nonce. -/
private theorem phase2_le_of_restricted_extraction
    (enc : Msg → F) (binds : (i : Fin M) → Stmt i → Nonce → Prop)
    (disclosed : Out → List (Fin L × Msg))
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)
    (k : I.K) (st : A.St) (σ : Cache H Chal) (log : List (Fin L → Msg)) (n : Nonce) :
    Pr{let z ← game2 S σ (A.phase2 st n)}[S.accepts z.1 z.2 = true ∧
        WinWT X enc binds disclosed k log n z.1] ≤
      Pr{let b ← (pure (decide (NonceHit S binds σ n)) : ProbComp Bool)}[b = true] + loss +
        Pr{let z ← (extractPhase2T X E A st σ n >>= fun r =>
          pure (k, log, r))}[GoodET X enc disclosed z.1 z.2.1 z.2.2] := by
  classical
  set W := WinWT X enc binds disclosed k log n
  set win : Out → (Fin M → Chal) → Prop := fun o ω => S.accepts o ω = true ∧ W o
  have hsplit : Pr{let z ← game2 S σ (A.phase2 st n)}[win z.1 z.2] ≤
      Pr{let z ← game2 S σ (A.phase2 st n)}[win z.1 z.2 ∧ ∀ i, σ (S.hashOf i z.1) = none] +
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
  have hfresh := game2_le_starVerifyRun (restrictS S W) σ (A.phase2 st n) win
    (fun o ω h => accepts_restrictT W o ω h)
  have hP := isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n)
  have hext : Pr{let r ← Rewinding.fixedTape.attempt (posRun S (phase2Prover A st σ n) q₂) E}[
      ∃ o ws, r.1 = some (o, ws) ∧ S.ok o = true ∧ W o ∧
        ∀ t, (X.layout.proof t).Good S o (ws t)] ≤
      Pr{let z ← (extractPhase2T X E A st σ n >>= fun r =>
        pure (k, log, r))}[GoodET X enc disclosed z.1 z.2.1 z.2.2] := by
    have e : (extractPhase2T X E A st σ n >>= fun r => pure (k, log, r)) =
        (fun z => (k, log, z.1)) <$> Rewinding.fixedTape.attempt
          (posRun S (phase2Prover A st σ n) q₂) E := by
      rw [extractPhase2T, bind_map_left, map_eq_bind_pure_comp]
      rfl
    rw [e, Functor.map_map]
    refine prEvent_mono _ _ _ fun r hr => ?_
    obtain ⟨o, ws, h1, h2, ⟨h3, -, h4⟩, h5⟩ := hr
    exact ⟨o, ws, h1, h2, h3, h4, h5⟩
  have e2 : game2 (restrictS S W) σ (A.phase2 st n) = game2 S σ (A.phase2 st n) := rfl
  rw [e2] at hfresh
  have hX := tsub_le_iff_right.mp (hExtract W (phase2Prover A st σ n) hP)
  have hwin := hfresh.trans (hX.trans (add_le_add_left hext _))
  exact hsplit.trans ((add_le_add hwin hbad).trans_eq (by ac_rfl))

variable [SampleableType Nonce]

open Classical in
/-- The game bound averaged over the key, first phase, and nonce. -/
private theorem stepA_of_restricted_extraction
    (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop)
    (disclosed : Out → List (Fin L × Msg))
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (unforgeExpT X enc issOK binds disclosed A) ≤
      Pr{let b ← badExpT (S := S) enc issOK binds A}[b = true] + loss +
        Pr{let z ← fullExtractT X enc issOK A E}[GoodET X enc disclosed z.1 z.2.1 z.2.2] := by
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
    (phase2_le_of_restricted_extraction X E loss hExtract enc binds disclosed A hq₂ k st σ log n)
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

/-- The full reduction bound for any extractor satisfying restricted extraction with loss. -/
theorem unforgeTreeAdvantageOfRestrictedExtraction
    [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop) (ν : Fin M → ℕ)
    (disclosed : Out → List (Fin L × Msg))
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOKT X enc disclosed) (hdom : DomOKT X) (hiss : IssLinkT X enc issOK)
    (hν : NonceBoundT binds ν) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (unforgeExpT X enc issOK binds disclosed A) ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce + loss +
      adv (forgeExp I X.sg (rForgeT X enc issOK A E)) +
      adv (keyExp I (rKeyT X enc issOK A E)) +
      adv (relExp (allGens X.sg X.pg) (rRelT X enc issOK A E)) +
      adv (collExp enc (rCollT X enc issOK disclosed A E)) +
      ∑ p, adv (brkExpT X p (rBrkT X enc issOK A E p)) := by
  have hA := stepA_of_restricted_extraction X E loss hExtract enc issOK binds disclosed A hq₂
  have hB := stepBT X enc issOK disclosed hcore hplug hwired hdisc hdom hiss A q₁ E hq₁
  have hC := stepCT (S := S) enc issOK binds ν hν A q₁ hq₁
  exact hA.trans ((add_le_add (add_le_add hC le_rfl) hB).trans_eq (by ac_rfl))

end

end Socket

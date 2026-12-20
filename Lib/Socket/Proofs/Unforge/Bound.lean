-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Win
import Socket.Proofs.Unforge.Step1

/-!
# P1.21 Step 3 of (U): the bound for one phase 1 and one nonce

For fixed key `k`, phase-1 state `st`, cache `σ`, log and nonce `n`, with the win condition
`W o` (core key `pk k`, every statement binds `n`, no logged vector satisfies `o`'s statement):

`Pr[phase 2 wins] ≤ [the nonce is bound by a cached input] + d(q₂+P+1)ℓ/N
                     + Pr[the extraction on phase 2 is good]`.

A win either has every verifier input fresh with respect to `σ` (then Step 1,
`game2_le_starVerifyRun`, and Step 2, `socketExtractionW`, apply to `restrictS S W`), or some
verifier input is cached and its statement binds `n` (`NonceHit`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- The win condition on the output, for a key, a log and a nonce. -/
def WinW (X : PairSocket F G L P S I) (enc : Msg → F)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop) (disclosed : Out → List (Fin L × Msg))
    (k : I.K) (log : List (Fin L → Msg)) (n : Nonce) (o : Out) : Prop :=
  X.pkOf (S.stmt 0 o) = I.pk k ∧ (∀ i, binds i (S.stmt i o) n) ∧
    ¬ ∃ M ∈ log, Sat X enc disclosed M o

omit [DecidableEq H] [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
open Classical in
theorem accepts_restrict (W : Out → Prop) (o : Out) (ω : Fin (P + 1) → Chal)
    (h : S.accepts o ω = true ∧ W o) : (restrictS S W).accepts o ω = true := by
  obtain ⟨h1, h2⟩ := h
  simp only [StarSetting.accepts, restrictS, Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨h1.1, decide_eq_true h2⟩, h1.2⟩

omit [SampleableType Nonce] in
open Classical in
/-- **The bound for one phase 1 and one nonce.** -/
theorem phase2_le (X : PairSocket F G L P S I) (enc : Msg → F)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop) (disclosed : Out → List (Fin L × Msg))
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) (k : I.K) (st : A.St)
    (σ : Cache H Chal) (log : List (Fin L → Msg)) (n : Nonce) :
    Pr{let z ← game2 S σ (A.phase2 st n)}[S.accepts z.1 z.2 = true ∧
        WinW X enc binds disclosed k log n z.1] ≤
      Pr{let b ← (pure (decide (NonceHit S binds σ n)) : ProbComp Bool)}[b = true] +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let z ← (extractPhase2 X A st σ n q₂ >>= fun r => pure (k, log, r))}[
          GoodE X enc disclosed z.1 z.2.1 z.2.2] := by
  classical
  set W := WinW X enc binds disclosed k log n
  set E : Out → (Fin (P + 1) → Chal) → Prop := fun o ω => S.accepts o ω = true ∧ W o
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
    (fun o ω h => accepts_restrict W o ω h)
  have hP := isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n)
  have hX := socketExtractionW S X.slot hd hκ W (phase2Prover A st σ n) q₂ hP
  have hext : Pr{let r ← (socketExtractor S (fun i => (X.slot i).compat)
        (phase2Prover A st σ n) q₂)}[∃ o π₂, r.1 = some (o, π₂) ∧ S.ok o = true ∧ W o ∧
          CompatPairs S X.slot o π₂] ≤
      Pr{let z ← (extractPhase2 X A st σ n q₂ >>= fun r => pure (k, log, r))}[
        GoodE X enc disclosed z.1 z.2.1 z.2.2] := by
    have e : (extractPhase2 X A st σ n q₂ >>= fun r => pure (k, log, r)) =
        (fun z => (k, log, z.1)) <$> socketExtractor S (fun i => (X.slot i).compat)
          (phase2Prover A st σ n) q₂ := by
      rw [extractPhase2, bind_map_left, map_eq_bind_pure_comp]
      rfl
    rw [e, Functor.map_map]
    refine prEvent_mono _ _ _ fun r hr => ?_
    obtain ⟨o, π₂, h1, h2, ⟨h3, -, h4⟩, h5⟩ := hr
    exact ⟨o, π₂, h1, h2, h3, h4, h5⟩
  have e2 : game2 (restrictS S W) σ (A.phase2 st n) = game2 S σ (A.phase2 st n) := rfl
  rw [e2] at hfresh
  have hX' := tsub_le_iff_right.mp hX
  simp only [Nat.cast_add, Nat.cast_one] at hX'
  have h1 := hfresh.trans (hX'.trans (add_le_add_left hext _))
  refine hsplit.trans ((add_le_add h1 hbad).trans (le_of_eq ?_))
  rw [add_comm, add_comm (Pr{let z ← (extractPhase2 X A st σ n q₂ >>= fun r => pure (k, log, r))}[
    GoodE X enc disclosed z.1 z.2.1 z.2.2]), add_assoc]

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Experiment

/-! # Success and run count for arbitrary tests of the original presentation

The event may depend on the sampled key, successful raw log and nonce.
The same first-accepting algorithm is used for every test. -/

open OracleComp OracleSpec ENNReal MeasureTheory Rewinding
namespace Socket.Credential.Pair
open Star FirstAccepting

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Issuance I R₁ R₂)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


noncomputable def original :
    ProbComp (I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) := do
  let k ← J.keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (J.offer X.frame.enc X.frame.admits k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  (fun r => (k, log, n, r)) <$> game2 S σ (A.phase2 st n)

open Classical in
noncomputable def prior (binds : ∀ i, Stmt i → Nonce → Prop)
    (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) : ProbComp Bool := do
  let k ← J.keyGen
  let (_, σ, _) ← (simulateQ (phase1Impl (J.offer X.frame.enc X.frame.admits k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  return decide (NonceHit S binds σ n)

omit [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] in
theorem prior_le [Fintype Nonce]
    (binds : ∀ i, Stmt i → Nonce → Prop) (ν : Fin (P+1) → ℕ)
    (hν : NonceBound binds ν) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let b ← prior X J binds A}[b = true] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce := by
  unfold prior
  refine prEvent_bind_le_of_support _ _ _ fun k _ => ?_
  refine prEvent_bind_le_of_support _ _ _ fun x hx => ?_
  obtain ⟨st, σ, log⟩ := x
  have bound := (J.prefixInvariant X.frame.enc X.frame.admits k _ q₁ (hq₁ _) _ hx).1
  refine le_trans (le_of_eq ?_) (prEvent_nonceHit_le S binds ν hν σ q₁ bound)
  simp

def Candidate (binds : ∀ i, Stmt i → Nonce → Prop) (test : Out → Prop)
    (k : I.Key) (n : Nonce) (r : ExtOut Out Proof) : Prop :=
  ∃ o π₂, r = some (o, π₂) ∧ S.ok o = true ∧
    (X.frame.pkOf o = I.pk k ∧ (∀ i, binds i (S.stmt i o) n) ∧ test o) ∧
    CompatPairs S X.slots o π₂

omit [SampleableType Nonce] in
open Classical in
private theorem phase2_le_candidate (X : Pair I G Msg S)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)
    (test : Out → Prop) (k : I.Key) (st : A.St) (σ : Cache H Chal) (n : Nonce) :
    Pr{let z ← game2 S σ (A.phase2 st n)}[S.accepts z.1 z.2 = true ∧
        X.frame.pkOf z.1 = I.pk k ∧ (∀ i, binds i (S.stmt i z.1) n) ∧ test z.1] ≤
      Pr{let b ← (pure (decide (NonceHit S binds σ n)) : ProbComp Bool)}[b = true] +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let r ← (extract S X.slots q₂ (phase2Prover A st σ n))}[Candidate X binds test k n r.1] := by
  let W (o : Out) := X.frame.pkOf o = I.pk k ∧ (∀ i, binds i (S.stmt i o) n) ∧ test o
  let E (o : Out) (ω : Fin (P + 1) → Chal) := S.accepts o ω = true ∧ W o
  have splitAccept : Pr{let z ← game2 S σ (A.phase2 st n)}[E z.1 z.2] ≤
      Pr{let z ← game2 S σ (A.phase2 st n)}[E z.1 z.2 ∧ ∀ i, σ (S.hashOf i z.1) = none] +
        Pr{let z ← game2 S σ (A.phase2 st n)}[NonceHit S binds σ n] := by
    refine (prEvent_mono _ _ _ fun z hz => ?_).trans (prEvent_or_le _ _ _)
    by_cases fresh : ∀ i, σ (S.hashOf i z.1) = none
    · exact Or.inl ⟨hz, fresh⟩
    · right
      push Not at fresh
      obtain ⟨i, hi⟩ := fresh
      exact ⟨i, _, Option.isSome_iff_ne_none.mpr hi, _, _, rfl, hz.2.2.1 i⟩
  have bad : Pr{let z ← game2 S σ (A.phase2 st n)}[NonceHit S binds σ n] ≤
      Pr{let b ← (pure (decide (NonceHit S binds σ n)) : ProbComp Bool)}[b = true] := by
    by_cases hit : NonceHit S binds σ n
    · simp [hit]
    · simp [hit]
  have fresh := game2_le_starVerifyRun (restrictS S W) σ (A.phase2 st n) E
    (fun o ω h => accepts_restrict W o ω h)
  have sameGame : game2 (restrictS S W) σ (A.phase2 st n) = game2 S σ (A.phase2 st n) := rfl
  rw [sameGame] at fresh
  have qBound := isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n)
  have extraction := tsub_le_iff_right.mp
    (firstAcceptingPair S X.slots d ℓ hd hκ q₂ (phase2Prover A st σ n) qBound W).1
  simp only [Nat.cast_add, Nat.cast_one] at extraction ⊢
  change _ ≤ _ + _ + Pr{let r ← (extract S X.slots q₂ (phase2Prover A st σ n))}[
    ∃ o π₂, r.1 = some (o, π₂) ∧ S.ok o = true ∧ W o ∧ CompatPairs S X.slots o π₂]
  exact splitAccept.trans ((add_le_add (fresh.trans extraction) bad).trans (le_of_eq (by ac_rfl)))

open Classical in
theorem accept_le_candidate (X : Pair I G Msg S) (J : Issuance I R₁ R₂)
    (test : I.Key → List (Fin L → Msg) → Nonce → Out → Prop) (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← original X J A}[S.accepts z.2.2.2.1 z.2.2.2.2 = true ∧
      X.frame.pkOf z.2.2.2.1 = I.pk z.1 ∧ (∀ i, binds i (S.stmt i z.2.2.2.1) z.2.2.1) ∧
      test z.1 z.2.1 z.2.2.1 z.2.2.2.1] ≤
      Pr{let b ← prior X J binds A}[b = true] +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let z ← recovery X J A q₂}[
          Candidate X binds (test z.1.1 z.1.2.1 z.1.2.2.1) z.1.1 z.1.2.2.1 z.1.2.2.2] := by
  unfold original prior recovery
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun k _ => ?_
  rw [prEvent_map, recoveryK]
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun x _ => ?_
  obtain ⟨st, σ, log⟩ := x
  dsimp only
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun n _ => ?_
  rw [prEvent_map, prEvent_map]
  exact phase2_le_candidate X binds hd hκ A q₂ hq₂ (test k log n) k st σ n

private theorem expectedCalls_bind_le_const {α β : Type} (draw : ProbComp α) (next : α → ProbComp (β × ℕ))
    (bound : ℝ≥0∞) (h : ∀ a, expectedCalls (next a) ≤ bound) :
    expectedCalls (draw >>= next) ≤ bound := by
  let : MeasurableSpace α := ⊤
  rw [expectedCalls_bind]
  calc
    _ ≤ ∫⁻ _, bound ∂𝒟[draw] := lintegral_mono h
    _ = bound * 𝒟[draw] Set.univ := lintegral_const _
    _ ≤ bound := mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)

/-- No conditioning on acceptance, nonce freshness, or successful extraction. -/
theorem recovery_cost (X : Pair I G Msg S) (J : Issuance I R₁ R₂) {d : ℕ} (hd : HashMult S d)
    (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ) :
    expRuns (recovery X J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  rw [recovery, expRuns_eq_expectedCalls]
  refine expectedCalls_bind_le_const _ _ _ fun k => ?_
  rw [expectedCalls_map_output (fun r => (k, r)), recoveryK]
  refine expectedCalls_bind_le_const _ _ _ fun ⟨st, σ, log⟩ => ?_
  refine expectedCalls_bind_le_const _ _ _ fun n => ?_
  rw [expectedCalls_map_output (fun r : ExtOut Out Proof => (log, n, r)), ← expRuns_eq_expectedCalls]
  simpa only [Nat.cast_add, Nat.cast_one] using
    extract_cost S X.slots d hd q₂ (phase2Prover A st σ n)

end Socket.Credential.Pair

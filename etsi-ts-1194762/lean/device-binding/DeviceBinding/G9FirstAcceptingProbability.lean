-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FirstAcceptingReductions
import DeviceBinding.G9RecoveryProbability

/-! # Joint recovery with first-accepting extraction

Only the key and nonce bindings restrict the original acceptance score.
On a prior verifier-address hit use the original nonce term. On fresh
addresses use the first locally accepting siblings and charge incompatible
returns to the extraction loss. The cost averages over both branches.
-/

open OracleComp OracleSpec ENNReal MeasureTheory Rewinding
namespace Socket.FirstAccepting
open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

def Candidate (X : PairSocket F G L P S I)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop) (k : I.K) (n : Nonce)
    (r : ExtOut Out Proof) : Prop :=
  ∃ o π₂, r = some (o, π₂) ∧ S.ok o = true ∧
    (X.pkOf (S.stmt 0 o) = I.pk k ∧ ∀ i, binds i (S.stmt i o) n) ∧
    CompatPairs S X.slot o π₂

omit [SampleableType Nonce] in
open Classical in
private theorem phase2_le_candidate (X : PairSocket F G L P S I)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)
    (k : I.K) (st : A.St) (σ : Cache H Chal) (n : Nonce) :
    Pr{let z ← game2 S σ (A.phase2 st n)}[S.accepts z.1 z.2 = true ∧
        X.pkOf (S.stmt 0 z.1) = I.pk k ∧ (∀ i, binds i (S.stmt i z.1) n)] ≤
      Pr{let b ← (pure (decide (NonceHit S binds σ n)) : ProbComp Bool)}[b = true] +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let r ← (extract S X.slot q₂ (phase2Prover A st σ n))}[Candidate X binds k n r.1] := by
  let W (o : Out) := X.pkOf (S.stmt 0 o) = I.pk k ∧ ∀ i, binds i (S.stmt i o) n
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
      exact ⟨i, _, Option.isSome_iff_ne_none.mpr hi, _, _, rfl, hz.2.2 i⟩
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
    (firstAcceptingPair S X.slot d ℓ hd hκ q₂ (phase2Prover A st σ n) qBound W).1
  simp only [Nat.cast_add, Nat.cast_one] at extraction ⊢
  change _ ≤ _ + _ + Pr{let r ← (extract S X.slot q₂ (phase2Prover A st σ n))}[
    ∃ o π₂, r.1 = some (o, π₂) ∧ S.ok o = true ∧ W o ∧ CompatPairs S X.slot o π₂]
  exact splitAccept.trans ((add_le_add (fresh.trans extraction) bad).trans (le_of_eq (by ac_rfl)))

open Classical in
theorem accept_le_candidate (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (nonceQualifiedAcceptExp X enc issOK binds A) ≤
      Pr{let b ← badExp (S := S) enc issOK binds A}[b = true] +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let z ← recovery X enc issOK A q₂}[
          Candidate X binds z.1.1 z.1.2.2.1 z.1.2.2.2] := by
  unfold adv nonceQualifiedAcceptExp badExp recovery
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun k _ => ?_
  rw [prEvent_map, recoveryK]
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun x _ => ?_
  obtain ⟨st, σ, log⟩ := x
  dsimp only
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun n _ => ?_
  rw [prEvent_map]
  refine le_trans (le_of_eq ?_) (phase2_le_candidate X binds hd hκ A q₂ hq₂ k st σ n)
  unfold game2
  refine congrArg _ ?_
  rw [map_bind, map_bind]
  refine bind_congr fun y => ?_
  obtain ⟨o, c⟩ := y
  dsimp only
  rw [map_bind, map_bind]
  refine bind_congr fun y => ?_
  obtain ⟨ω, c'⟩ := y
  simp

open Classical in
theorem candidate_le_checked [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    (disclosed : Out → List (Fin L × Msg))
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X) (hiss : IssLink X enc issOK)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ q₂ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← recovery X enc issOK A q₂}[
      Candidate X binds z.1.1 z.1.2.2.1 z.1.2.2.2] ≤
      Pr{let z ← recovery X enc issOK A q₂}[RecoveryEvent X enc issOK binds disclosed z.1] +
      B_FA X enc issOK A q₂ disclosed := by
  rw [B_FA, adv_forgeFA, adv_keyFA, adv_relFA, adv_collFA]
  simp only [adv_brkFA]
  refine (prEvent_mono_of_support _ _ (fun z =>
    let k := z.1.1
    let log := z.1.2.1
    let r := z.1.2.2.2
    RecoveryEvent X enc issOK binds disclosed z.1 ∨
      (SigEq X.sg (I.dom (I.pk k)) (I.sk k) (forgeOut X r).1 (forgeOut X r).2.1
        (forgeOut X r).2.2 ∧ (forgeOut X r).1 ∉ log.map fun M i => enc (M i)) ∨
      keyOut X r = I.sk k ∨ IsGenRel (allGens X.sg X.pg) (relOut X r) ∨
      ((collOut enc disclosed log r).1 ≠ (collOut enc disclosed log r).2 ∧
        enc (collOut enc disclosed log r).1 = enc (collOut enc disclosed log r).2) ∨
      ∃ p, ∃ s b, brkOut X p r = some (s, b) ∧ (X.meaning p).breaks s b)
    fun z hz hc => ?_).trans ?_
  · have logged := recovery_log X enc issOK A q₂ q₁ hq₁ hz
    obtain ⟨o, π₂, hr, hok, ⟨hpk, hnonce⟩, hpairs⟩ := hc
    rcases recovery_cases X enc issOK disclosed hcore hplug hwired hdisc hdom hiss
      z.1.1 z.1.2.1 o π₂ (fun M hm => (logged M hm).1) hok hpk hpairs with checked | broken
    · exact Or.inl ⟨o, π₂, hr, hok, hpk, hnonce, hpairs, checked⟩
    · exact Or.inr (by simpa only [hr] using broken)
  · refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    rw [add_assoc, add_assoc, add_assoc]
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

/-- The same extraction supplies all the reduction events and the checked joint result. -/
theorem recoverFA [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop) (ν : Fin (P + 1) → ℕ)
    (disclosed : Out → List (Fin L × Msg)) (d ℓ : ℕ)
    (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X) (hiss : IssLink X enc issOK)
    (hν : NonceBound binds ν)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ q₂ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (nonceQualifiedAcceptExp X enc issOK binds A) ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
      (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
      B_FA X enc issOK A q₂ disclosed +
      Pr{let z ← recovery X enc issOK A q₂}[RecoveryEvent X enc issOK binds disclosed z.1] := by
  have hA := accept_le_candidate X enc issOK binds hd hκ A q₂ hq₂
  have hB := candidate_le_checked X enc issOK binds disclosed hcore hplug hwired hdisc hdom hiss A q₁ q₂ hq₁
  have hC := stepC (S := S) enc issOK binds ν hν A q₁ hq₁
  exact hA.trans ((add_le_add (add_le_add hC le_rfl) hB).trans (le_of_eq (by ac_rfl)))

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
theorem recovery_cost (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) {d : ℕ} (hd : HashMult S d)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    expRuns (recovery X enc issOK A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  rw [recovery, expRuns_eq_expectedCalls]
  refine expectedCalls_bind_le_const _ _ _ fun k => ?_
  rw [expectedCalls_map_output (fun r => (k, r)), recoveryK]
  refine expectedCalls_bind_le_const _ _ _ fun ⟨st, σ, log⟩ => ?_
  refine expectedCalls_bind_le_const _ _ _ fun n => ?_
  rw [expectedCalls_map_output (fun r : ExtOut Out Proof => (log, n, r)), ← expRuns_eq_expectedCalls]
  simpa only [Nat.cast_add, Nat.cast_one] using
    extract_cost S X.slot d hd q₂ (phase2Prover A st σ n)

end Socket.FirstAccepting

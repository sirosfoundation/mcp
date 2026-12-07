-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9RecoveryCertificate
import Socket.Proofs.Unforge.Theorem

/-! # Joint recovery in the nonce-qualified ROM experiment

The acceptance experiment checks the issuing key and all nonce bindings.
Its extraction retains the successful-issuance log, sampled nonce, compatible
proofs and complete-run count from one execution of the socket extractor.
-/

open OracleComp OracleSpec ENNReal MeasureTheory Rewinding

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

open Classical in
/-- Verification under the issuing key and sampled nonce. -/
noncomputable def nonceQualifiedAcceptExp (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) : ProbComp Bool := do
  let k ← I.keyGen
  let (st, σ, _) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  let (o, σ') ← (simulateQ roImpl (A.phase2 st n)).run σ
  let (ω, _) ← (seqFin fun i => roStep (S.hashOf i o)).run σ'
  pure (decide (S.accepts o ω = true ∧ X.pkOf (S.stmt 0 o) = I.pk k ∧
    (∀ i, binds i (S.stmt i o) n)))

/-- The socket extraction before forgetting the sampled nonce and run count. -/
noncomputable def fullRecoveryExtract (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    ProbComp ((I.K × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let k ← I.keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  (fun r => ((k, log, n, r.1), r.2)) <$>
    socketExtractor S (fun i => (X.slot i).compat) (phase2Prover A st σ n) q₂

/-- A checked certificate with the original statement's nonce bindings. -/
def RecoveryEvent (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    (disclosed : Out → List (Fin L × Msg))
    (z : I.K × List (Fin L → Msg) × Nonce × ExtOut Out Proof) : Prop :=
  ∃ o π₂, z.2.2.2 = some (o, π₂) ∧ S.ok o = true ∧ X.pkOf (S.stmt 0 o) = I.pk z.1 ∧
    (∀ i, binds i (S.stmt i o) z.2.2.1) ∧ CompatPairs S X.slot o π₂ ∧
    RecoveryChecked X enc issOK disclosed z.1 z.2.1 o π₂

/-- All named reduction events are measured on the projection of this experiment. -/
theorem fullRecoveryExtract_forget (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    (fun z => (z.1.1, z.1.2.1, z.1.2.2.2)) <$> fullRecoveryExtract X enc issOK A q₂ =
      fullExtract X enc issOK A q₂ := by
  simp only [fullRecoveryExtract, fullExtract, selfExtractK, extractPhase2, map_eq_bind_pure_comp,
    Function.comp_apply, bind_assoc, pure_bind]

private def RecoveryCandidate (X : PairSocket F G L P S I)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop) (k : I.K) (n : Nonce)
    (r : ExtOut Out Proof) : Prop :=
  ∃ o π₂, r = some (o, π₂) ∧ S.ok o = true ∧
    (X.pkOf (S.stmt 0 o) = I.pk k ∧ ∀ i, binds i (S.stmt i o) n) ∧
    CompatPairs S X.slot o π₂

omit [SampleableType Nonce] in
open Classical in
private theorem phase2_le_recovery (X : PairSocket F G L P S I)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)
    (k : I.K) (st : A.St) (σ : Cache H Chal) (n : Nonce) :
    Pr{let z ← game2 S σ (A.phase2 st n)}[S.accepts z.1 z.2 = true ∧
        X.pkOf (S.stmt 0 z.1) = I.pk k ∧ (∀ i, binds i (S.stmt i z.1) n)] ≤
      Pr{let b ← (pure (decide (NonceHit S binds σ n)) : ProbComp Bool)}[b = true] +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let r ← (socketExtractor S (fun i => (X.slot i).compat)
          (phase2Prover A st σ n) q₂)}[RecoveryCandidate X binds k n r.1] := by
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
    (socketExtractionW S X.slot hd hκ W (phase2Prover A st σ n) q₂ qBound)
  simp only [Nat.cast_add, Nat.cast_one] at extraction ⊢
  change _ ≤ _ + _ + Pr{let r ← (socketExtractor S (fun i => (X.slot i).compat)
    (phase2Prover A st σ n) q₂)}[∃ o π₂, r.1 = some (o, π₂) ∧ S.ok o = true ∧
      W o ∧ CompatPairs S X.slot o π₂]
  exact splitAccept.trans ((add_le_add (fresh.trans extraction) bad).trans (le_of_eq (by ac_rfl)))

open Classical in
private theorem stepA_recovery (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (nonceQualifiedAcceptExp X enc issOK binds A) ≤
      Pr{let b ← badExp (S := S) enc issOK binds A}[b = true] +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        Pr{let z ← fullRecoveryExtract X enc issOK A q₂}[
          RecoveryCandidate X binds z.1.1 z.1.2.2.1 z.1.2.2.2] := by
  unfold adv nonceQualifiedAcceptExp badExp fullRecoveryExtract
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun k _ => ?_
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun x _ => ?_
  obtain ⟨st, σ, log⟩ := x
  dsimp only
  refine prEvent_bind_le_add3 _ _ _ _ _ _ _ _ fun n _ => ?_
  rw [prEvent_map]
  refine le_trans (le_of_eq ?_) (phase2_le_recovery X binds hd hκ A q₂ hq₂ k st σ n)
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
private theorem stepB_recovery [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    (disclosed : Out → List (Fin L × Msg))
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOK X enc disclosed) (hdom : DomOK X) (hiss : IssLink X enc issOK)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ q₂ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← fullRecoveryExtract X enc issOK A q₂}[
      RecoveryCandidate X binds z.1.1 z.1.2.2.1 z.1.2.2.2] ≤
      Pr{let z ← fullRecoveryExtract X enc issOK A q₂}[RecoveryEvent X enc issOK binds disclosed z.1] +
      (adv (forgeExp I X.sg (rForge (Nonce := Nonce) X enc issOK A q₂)) +
      adv (keyExp I (rKey (Nonce := Nonce) X enc issOK A q₂)) +
      adv (relExp (allGens X.sg X.pg) (rRel (Nonce := Nonce) X enc issOK A q₂)) +
      adv (collExp enc (rColl (Nonce := Nonce) X enc issOK disclosed A q₂)) +
      ∑ p, adv (brkExp X p (rBrk (Nonce := Nonce) X enc issOK A q₂ p))) := by
  rw [adv_forge, adv_key, adv_rel, adv_coll]
  simp only [adv_brk, ← fullRecoveryExtract_forget X enc issOK A q₂, prEvent_map]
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
  · have projected : (z.1.1, z.1.2.1, z.1.2.2.2) ∈ support (fullExtract X enc issOK A q₂) := by
      rw [← fullRecoveryExtract_forget X enc issOK A q₂, support_map]
      exact ⟨z, hz, rfl⟩
    have logged := fullExtract_log X enc issOK A q₁ q₂ hq₁ _ projected
    obtain ⟨o, π₂, hr, hok, ⟨hpk, hnonce⟩, hpairs⟩ := hc
    rcases recovery_cases X enc issOK disclosed hcore hplug hwired hdisc hdom hiss
      z.1.1 z.1.2.1 o π₂ logged hok hpk hpairs with checked | broken
    · exact Or.inl ⟨o, π₂, hr, hok, hpk, hnonce, hpairs, checked⟩
    · exact Or.inr (by simpa only [hr] using broken)
  · refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    rw [add_assoc, add_assoc, add_assoc]
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

/-- The original nonce-qualified acceptance probability is bounded by the
ordinary losses and the probability of one checked joint recovery. -/
theorem recover [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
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
      adv (forgeExp I X.sg (rForge (Nonce := Nonce) X enc issOK A q₂)) +
      adv (keyExp I (rKey (Nonce := Nonce) X enc issOK A q₂)) +
      adv (relExp (allGens X.sg X.pg) (rRel (Nonce := Nonce) X enc issOK A q₂)) +
      adv (collExp enc (rColl (Nonce := Nonce) X enc issOK disclosed A q₂)) +
      ∑ p, adv (brkExp X p (rBrk (Nonce := Nonce) X enc issOK A q₂ p)) +
      Pr{let z ← fullRecoveryExtract X enc issOK A q₂}[RecoveryEvent X enc issOK binds disclosed z.1] := by
  have hA := stepA_recovery X enc issOK binds hd hκ A q₂ hq₂
  have hB := stepB_recovery X enc issOK binds disclosed hcore hplug hwired hdisc hdom hiss A q₁ q₂ hq₁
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

/-- An unconditional expected complete-run bound for the same joint recovery experiment. -/
theorem fullRecoveryExtract_cost (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    expRuns (fullRecoveryExtract X enc issOK A q₂) ≤ 1 + (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) := by
  rw [fullRecoveryExtract, expRuns_eq_expectedCalls]
  refine expectedCalls_bind_le_const _ _ _ fun k => ?_
  refine expectedCalls_bind_le_const _ _ _ fun ⟨st, σ, log⟩ => ?_
  refine expectedCalls_bind_le_const _ _ _ fun n => ?_
  rw [expectedCalls_map_output (fun r : ExtOut Out Proof => (k, log, n, r)) _,
    ← expRuns_eq_expectedCalls]
  simpa only [Nat.cast_add, Nat.cast_one] using
    (socketExtractorCost S X.slot d ℓ hd hκ (phase2Prover A st σ n) q₂
      (isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n)))

end Socket

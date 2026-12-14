-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FirstAcceptingCenter
import Socket.Proofs.Unforge.Theorem

/-! # First-accepting reductions for pre-nonce issuance

The two signing-oracle reductions forward issuance before the nonce. The
other three play the issuer themselves. Only their output maps are shared
with the compatible-search reductions. All five advantages are projected
from one experiment, including the original raw issuance log.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.FirstAccepting
open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

variable (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)

/-- Self-play with a fixed key. Keep the nonce, raw log and complete-run count. -/
noncomputable def recoveryK (k : I.K) :
    ProbComp ((List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  (fun r => ((log, n, r.1), r.2)) <$> extract S X.slot q₂ (phase2Prover A st σ n)

noncomputable def recovery :
    ProbComp ((I.K × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let k ← I.keyGen
  (fun r => ((k, r.1), r.2)) <$> recoveryK X enc issOK A q₂ k

/-- Only phase one can extend the external signing log. -/
noncomputable def forwarded (pk : I.PK) :
    OracleComp (unifSpec + SignSpec F G L) (ExtOut Out Proof) := do
  let (st, σ) ← (simulateQ (phase1Fwd enc issOK) (A.phase1 pk)).run (fun _ => none)
  let n ← liftComp ($ᵗ Nonce) (unifSpec + SignSpec F G L)
  liftComp (Prod.fst <$> extract S X.slot q₂ (phase2Prover A st σ n)) (unifSpec + SignSpec F G L)

/-- Exact equality including the order and multiplicity of successful issuances. -/
theorem forwarded_world (k : I.K) :
    (simulateQ (signImpl I k) (forwarded X enc issOK A q₂ (I.pk k))).run [] =
      (fun z => (z.1.2.2, z.1.1.map fun M i => enc (M i))) <$> recoveryK X enc issOK A q₂ k := by
  have h := phase1_world I k enc issOK (A.phase1 (I.pk k)) (fun _ => none) []
  simp only [List.map_nil] at h
  simp only [forwarded, recoveryK, simulateQ_bind, StateT.run_bind, h, bind_map_left, map_bind]
  refine bind_congr fun ⟨st, σ, log⟩ => ?_
  simp only [signImpl_liftComp, bind_map_left, Functor.map_map]

/-- Every entry of this particular log was admitted and signed under the sampled key. -/
theorem recovery_log (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    {z} (hz : z ∈ support (recovery X enc issOK A q₂)) :
    ∀ M ∈ z.1.2.1, issOK M ∧ (gameIssue enc issOK z.1.1 M).isSome := by
  simp only [recovery, recoveryK, map_bind, Functor.map_map, mem_support_bind_iff, support_map] at hz
  obtain ⟨k, -, ⟨st, σ, log⟩, hphase, n, -, r, -, rfl⟩ := hz
  obtain ⟨-, hlog⟩ := phase1_inv _ _ q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ _))
    _ _ [] (by simp) _ hphase
  intro M hM
  have signed := (hlog M hM).resolve_left (by simp)
  refine ⟨?_, signed⟩
  by_contra refused
  simp [gameIssue, refused] at signed

noncomputable def rForgeFA (pk : I.PK) :=
  forgeOut X <$> forwarded X enc issOK A q₂ pk

noncomputable def rKeyFA (pk : I.PK) :=
  keyOut X <$> forwarded X enc issOK A q₂ pk

noncomputable def rRelFA :=
  (fun z => relOut X z.1.2.2.2) <$> recovery X enc issOK A q₂

noncomputable def rCollFA [Inhabited Msg] (disclosed : Out → List (Fin L × Msg)) :=
  (fun z => collOut enc disclosed z.1.2.1 z.1.2.2.2) <$> recovery X enc issOK A q₂

noncomputable def rBrkFA (p : Fin P) :=
  (fun z => brkOut X p z.1.2.2.2) <$> recovery X enc issOK A q₂

/-- Sum of the new advantages in the original primitive games. -/
noncomputable def B_FA [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (disclosed : Out → List (Fin L × Msg)) : ℝ≥0∞ :=
  adv (forgeExp I X.sg (rForgeFA X enc issOK A q₂)) +
  adv (keyExp I (rKeyFA X enc issOK A q₂)) +
  adv (relExp (allGens X.sg X.pg) (rRelFA X enc issOK A q₂)) +
  adv (collExp enc (rCollFA X enc issOK A q₂ disclosed)) +
  ∑ p, adv (brkExp X p (rBrkFA X enc issOK A q₂ p))

open Classical in
theorem adv_forgeFA :
    adv (forgeExp I X.sg (rForgeFA X enc issOK A q₂)) =
      Pr{let z ← recovery X enc issOK A q₂}[
        let f := forgeOut X z.1.2.2.2
        SigEq X.sg (I.dom (I.pk z.1.1)) (I.sk z.1.1) f.1 f.2.1 f.2.2 ∧
          f.1 ∉ z.1.2.1.map fun M i => enc (M i)] := by
  unfold adv forgeExp recovery
  simp only [rForgeFA, simulateQ_map, StateT.run_map, forwarded_world, Functor.map_map]
  simp [map_bind]

theorem adv_keyFA [DecidableEq F] :
    adv (keyExp I (rKeyFA X enc issOK A q₂)) =
      Pr{let z ← recovery X enc issOK A q₂}[keyOut X z.1.2.2.2 = I.sk z.1.1] := by
  unfold adv keyExp recovery
  simp only [rKeyFA, simulateQ_map, StateT.run_map, forwarded_world, Functor.map_map]
  simp [map_bind]

theorem adv_relFA :
    adv (relExp (allGens X.sg X.pg) (rRelFA X enc issOK A q₂)) =
      Pr{let z ← recovery X enc issOK A q₂}[IsGenRel (allGens X.sg X.pg) (relOut X z.1.2.2.2)] := by
  simp [adv, relExp, rRelFA]

theorem adv_collFA [DecidableEq Msg] [DecidableEq F] [Inhabited Msg]
    (disclosed : Out → List (Fin L × Msg)) :
    adv (collExp enc (rCollFA X enc issOK A q₂ disclosed)) =
      Pr{let z ← recovery X enc issOK A q₂}[
        let c := collOut enc disclosed z.1.2.1 z.1.2.2.2
        c.1 ≠ c.2 ∧ enc c.1 = enc c.2] := by
  simp [adv, collExp, rCollFA]

open Classical in
theorem adv_brkFA (p : Fin P) :
    adv (brkExp X p (rBrkFA X enc issOK A q₂ p)) =
      Pr{let z ← recovery X enc issOK A q₂}[∃ s b, brkOut X p z.1.2.2.2 = some (s, b) ∧
        (X.meaning p).breaks s b] := by
  simp only [adv, brkExp, rBrkFA, bind_map_left]
  refine prEvent_bind_pure_congr _ _ _ fun z => ?_
  split
  · rename_i s b e
    simp [e]
  · rename_i e
    simp [e]

end Socket.FirstAccepting

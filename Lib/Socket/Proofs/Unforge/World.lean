-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Bad

/-!
# P1.17 Step 3 of (U): the forwarded world is the game's world

A reduction against assumption a) forwards issuance to the signing oracle (`phase1Fwd`), which
logs `enc ∘ M` exactly when the game's issuer logs `M` (a signature is returned). So:

* `signImpl_liftComp`: the signing oracle passes a lifted computation through, log unchanged;
* `phase1_world`: phase 1 forwarded, under the signing oracle from log `log.map enc`, is the
  game's phase 1 from log `log`, with the log mapped by `enc`;
* `fwdExtract_world`: the extraction of `rForge` and `rKey` under the signing oracle is the
  self-played extraction `selfExtractK k` with the log mapped by `enc`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L : ℕ}

omit [Field F] [AddCommGroup G] [Module F G] in
/-- The signing oracle passes a lifted computation through. -/
theorem signImpl_liftComp (I : Issuer F G L) (k : I.K) {α : Type} (oa : ProbComp α)
    (s : List (Fin L → F)) :
    (simulateQ (signImpl I k) (liftComp oa (unifSpec + SignSpec F G L))).run s =
      (fun a => (a, s)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t f ih =>
    simp only [liftComp_bind, simulateQ_bind, StateT.run_bind]
    have hq : (simulateQ (signImpl I k) (liftComp (liftM (unifSpec.query t) : ProbComp _)
        (unifSpec + SignSpec F G L))).run s = (fun a => (a, s)) <$> liftM (unifSpec.query t) := by
      simp only [liftComp_query]
      change (simulateQ (signImpl I k)
        (liftM ((unifSpec + SignSpec F G L).query (.inl t)))).run s = _
      rw [simulateQ_spec_query]
      simp [signImpl]
    rw [hq, bind_map_left, map_bind]
    exact bind_congr fun a => ih a s

variable {H Chal Msg : Type} [DecidableEq H] [SampleableType Chal]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- One query of phase 1: forwarded versus the game's. -/
theorem phase1_bridge (I : Issuer F G L) (k : I.K) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (t : (Phase1Spec H Chal F G Msg L).Domain)
    (σ : Cache H Chal) (log : List (Fin L → Msg)) :
    (simulateQ (signImpl I k) ((phase1Fwd enc issOK t).run σ)).run
        (log.map fun M i => enc (M i)) =
      (fun z => ((z.1, z.2.1), z.2.2.map fun M i => enc (M i))) <$>
        (phase1Impl (gameIssue enc issOK k) t).run (σ, log) := by
  classical
  rcases t with t | M
  · have e1 : (phase1Fwd (H := H) (Chal := Chal) (Msg := Msg) (G := G) enc issOK (.inl t)).run σ =
        liftComp ((roImpl t).run σ) (unifSpec + SignSpec F G L) := rfl
    have e2 : (phase1Impl (gameIssue enc issOK k) (.inl t)).run (σ, log) =
        (fun vc => (vc.1, (vc.2, log))) <$> (roImpl t).run σ := by
      rw [map_eq_bind_pure_comp]
      rfl
    rw [e1, e2, signImpl_liftComp, Functor.map_map]
    rfl
  · by_cases hM : issOK M
    · cases hs : I.sign k (fun i => enc (M i)) with
      | some sig =>
        simp [phase1Fwd, phase1Impl, gameIssue, hM, hs, StateT.run, signImpl]
        rfl
      | none =>
        simp [phase1Fwd, phase1Impl, gameIssue, hM, hs, StateT.run, signImpl]
        rfl
    · simp [phase1Fwd, phase1Impl, gameIssue, hM, StateT.run]
      rfl

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **Phase 1 forwarded is the game's phase 1.** -/
theorem phase1_world (I : Issuer F G L) (k : I.K) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) {α : Type} (oa : OracleComp (Phase1Spec H Chal F G Msg L) α)
    (σ : Cache H Chal) (log : List (Fin L → Msg)) :
    (simulateQ (signImpl I k) ((simulateQ (phase1Fwd enc issOK) oa).run σ)).run
        (log.map fun M i => enc (M i)) =
      (fun z => ((z.1, z.2.1), z.2.2.map fun M i => enc (M i))) <$>
        (simulateQ (phase1Impl (gameIssue enc issOK k)) oa).run (σ, log) := by
  induction oa using OracleComp.inductionOn generalizing σ log with
  | pure x => simp
  | query_bind t f ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rw [phase1_bridge, bind_map_left, map_bind]
    exact bind_congr fun z => ih z.1 z.2.1 z.2.2

section ext

variable {P : ℕ} {Stmt Proof Commit : Fin (P + 1) → Type} {Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
  [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] {Nonce : Type} [SampleableType Nonce]

/-- The self-played extraction for the key `k` (the body of `selfExtract`). -/
noncomputable def selfExtractK (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (k : I.K) : ProbComp (List (Fin L → Msg) × Option (Out × ((i : Fin (P + 1)) → Proof i))) := do
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  let r ← extractPhase2 X A st σ n q₂
  pure (log, r)

/-- **The forwarded extraction is the self-played one**, with the log mapped by `enc`. -/
theorem fwdExtract_world (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (k : I.K) :
    (simulateQ (signImpl I k) (fwdExtract X enc issOK A q₂ (I.pk k))).run [] =
      (fun z => (z.2, z.1.map fun M i => enc (M i))) <$> selfExtractK X enc issOK A q₂ k := by
  have h1 := phase1_world I k enc issOK (A.phase1 (I.pk k)) (fun _ => none) []
  simp only [List.map_nil] at h1
  unfold fwdExtract selfExtractK
  simp only [simulateQ_bind, StateT.run_bind]
  rw [h1, bind_map_left, map_bind]
  refine bind_congr fun z => ?_
  obtain ⟨st, σ, log⟩ := z
  simp only [signImpl_liftComp, bind_map_left, map_bind, map_pure]
  refine bind_congr fun n => ?_
  rw [map_eq_bind_pure_comp]
  rfl

end ext

end Socket

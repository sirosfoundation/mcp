-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Budget
import Socket.Credential.RunLimit

/-! # Limited replay for the actual signature-independent issuer reductions

Every issuer query precedes the nonce and the limit applies only to
phase-two executions. Stopping returns no siblings and preserves the
entire first phase and nonce. The program does not evaluate later calls.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Issuance I R₁ R₂)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)



open FirstAccepting Rewinding

variable (T : ℕ)

noncomputable def limitedPhase (st : A.St) (σ : Cache H Chal) (n : Nonce) :=
  fixedTape.attempt (posRun S (phase2Prover A st σ n) q₂)
    (RunLimit.stop T none (alg S X.slots q₂))

omit [SampleableType Nonce] in
theorem limitedPhase_law (st : A.St) (σ : Cache H Chal) (n : Nonce) :
    X.limitedPhase A q₂ T st σ n =ᵈ
      RunLimit.clip T none <$> extract S X.slots q₂ (phase2Prover A st σ n) :=
  RunLimit.attempt_law _ _ _ _ _

omit [DecidableEq H] [Inhabited Chal] in
theorem limitedPhase_budget :
    IsQueryBoundP (RunLimit.stop T none (alg S X.slots q₂)) (fun t => t.isRight = true) T :=
  RunLimit.budget _ _ _

/-- Self-play with a fixed key. Keep the nonce, raw log and complete-run count. -/
noncomputable def limitedRunK (k : I.Key) :
    ProbComp ((List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let (st, σ, log) ← (simulateQ (phase1Impl (J.offer X.frame.enc X.frame.admits k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  (fun r => ((log, n, r.1), r.2)) <$> X.limitedPhase A q₂ T st σ n

noncomputable def limitedRun :
    ProbComp ((I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let k ← J.keyGen
  (fun r => ((k, r.1), r.2)) <$> limitedRunK X J A q₂ T k

/-- Only phase one can extend the external signing log. -/
noncomputable def limitedForward (pk : I.Public) :
    OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) (ExtOut Out Proof) := do
  let (st, σ) ← (simulateQ (Issuance.forward X.frame.enc X.frame.admits) (A.phase1 pk)).run (fun _ => none)
  let n ← liftComp ($ᵗ Nonce) (unifSpec + Issuance.Send F R₁ R₂ L)
  liftComp (Prod.fst <$> X.limitedPhase A q₂ T st σ n) (unifSpec + Issuance.Send F R₁ R₂ L)

/-- Exact equality including the order and multiplicity of successful issuances. -/
theorem limitedForward_world (k : I.Key) :
    (simulateQ (J.signImpl k) (limitedForward X A q₂ T (I.pk k))).run [] =
      (fun z => (z.1.2.2, z.1.1.map fun M i => X.frame.enc (M i))) <$> limitedRunK X J A q₂ T k := by
  have h := Issuance.phase1_world J k X.frame.enc X.frame.admits (A.phase1 (I.pk k)) (fun _ => none) []
  simp only [List.map_nil] at h
  simp only [limitedForward, limitedRunK, simulateQ_bind, StateT.run_bind, h, bind_map_left, map_bind]
  refine bind_congr fun ⟨st, σ, log⟩ => ?_
  simp only [Issuance.signImpl_liftComp, bind_map_left, Functor.map_map]


def truncate {K M N E : Type} (T : ℕ) (z : (K × List M × N × Option E) × ℕ) :=
  if T < z.2 then ((z.1.1,z.1.2.1,z.1.2.2.1,none),T) else z

theorem limitedRun_law :
    X.limitedRun J A q₂ T =ᵈ truncate T <$> X.recovery J A q₂ := by
  simp only [limitedRun,limitedRunK,recovery,recoveryK,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  rintro ⟨st,σ,log⟩
  apply EvalDistEq.bind_right
  intro nonce
  refine EvalDistEq.trans ((X.limitedPhase_law A q₂ T st σ nonce).map _) ?_
  rw [Functor.map_map]
  refine EvalDistEq.of_forall_prEvent_eq fun pred => ?_
  rw [prEvent_map,prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z _ => ?_
  dsimp only [Function.comp_apply,RunLimit.clip,truncate]
  split <;> rfl

theorem limitedForward_budget (pk : I.Public) (s : ℕ)
    (h : IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s) :
    IsQueryBoundP (X.limitedForward A q₂ T pk) (fun q => q.isRight = true) s := by
  unfold limitedForward
  refine isQueryBoundP_bind (n := s) (m := 0) (X.forward_budget _ s h _) ?_
  rintro ⟨st,σ⟩ _
  exact isQueryBoundP_bind (n := 0) (m := 0) (coin_free _) (fun _ _ => coin_free _)

end Socket.Credential.Pair

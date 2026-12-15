-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FreshPrefix
import Socket.Credential.MachineScans

/-! # Public and original experiments drawing a fresh ticket online -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


noncomputable def onlineStart :=
  (do
    let k ← J.keyGen
    let (st, σ, log) ← (simulateQ (J.onlinePhase k X.frame.enc X.frame.admits)
      (A.phase1 (I.pk k))).run ((fun _ => none), [])
    pure (k, st, σ, log) : ProbComp (I.Key × A.St × Cache H Chal × List (Fin L → Msg)))

noncomputable def onlineTrial {W : Type}
    (attack : I.Public → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) W) :
    ProbComp (I.Key × W × List (Fin L → F)) := do
  let k ← J.keyGen
  (fun r => (k,r.1,r.2)) <$> (simulateQ (J.online k) (attack (I.pk k))).run []

variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
local notation "Tape" => J.install s

theorem onlineTrial_law {W : Type}
    (attack : I.Public → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) W)
    (bound : ∀ pk, IsQueryBoundP (attack pk) (fun q => q.isRight = true) s) :
    machineTrial Tape attack =ᵈ onlineTrial J attack := by
  unfold machineTrial onlineTrial
  refine EvalDistEq.bind EvalDistEq.rfl fun k => ?_
  simp only [map_eq_bind_pure_comp]
  exact J.online_law k s (attack (I.pk k)) s
    ((isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp (bound _))
    [] (fun a l => pure (k,a,l))

include hs
omit [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Nonce] in
theorem onlineStart_law :
    X.machineStart Tape A =ᵈ X.onlineStart J A := by
  unfold machineStart onlineStart
  refine EvalDistEq.bind EvalDistEq.rfl fun k => ?_
  exact J.onlinePhase_law k X.frame.enc X.frame.admits s (A.phase1 (I.pk k))
    s (hs _) (fun _ => none) [] (fun st σ l => pure (k,st,σ,l))

noncomputable def onlineOriginal :
    ProbComp (I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) := do
  let (k,st,σ,log) ← X.onlineStart J A
  let n ← $ᵗ Nonce
  (fun r => (k, log, n, r)) <$> game2 S σ (A.phase2 st n)

omit [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] in
theorem onlineOriginal_law :
    X.machineOriginal Tape A =ᵈ X.onlineOriginal J A :=
  EvalDistEq.bind (X.onlineStart_law J A s hs) fun _ => EvalDistEq.rfl

noncomputable def onlineRetained :
    ProbComp (((I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) ×
      ExtOut Out Proof) × ℕ) := do
  let (k,st,σ,log) ← X.onlineStart J A
  let n ← $ᵗ Nonce
  (fun r => (((k, log, n, Trace.fromLive σ S r.1.1),r.1.2),r.2)) <$>
    Trace.replay S X.slots q₂ (phase2Prover A st σ n)

theorem onlineRetained_law :
    X.machineRetained Tape A q₂ =ᵈ X.onlineRetained J A q₂ :=
  EvalDistEq.bind (X.onlineStart_law J A s hs) fun _ => EvalDistEq.rfl

noncomputable def onlineRecovery :
    ProbComp ((I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let (k,st,σ,log) ← X.onlineStart J A
  let n ← $ᵗ Nonce
  (fun r => ((k,log,n,r.1),r.2)) <$> FirstAccepting.extract S X.slots q₂ (phase2Prover A st σ n)

theorem onlineRecovery_law :
    X.machineRecovery Tape A q₂ =ᵈ X.onlineRecovery J A q₂ :=
  EvalDistEq.bind (X.onlineStart_law J A s hs) fun _ => EvalDistEq.rfl

noncomputable def onlineLimited (limit : ℕ) :
    ProbComp ((I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let (k,st,σ,log) ← X.onlineStart J A
  let n ← $ᵗ Nonce
  (fun r => ((k,log,n,r.1),r.2)) <$> X.limitedPhase A q₂ limit st σ n

theorem onlineLimited_law (n : ℕ) :
    X.machineLimited Tape A q₂ n =ᵈ X.onlineLimited J A q₂ n :=
  EvalDistEq.bind (X.onlineStart_law J A s hs) fun _ => EvalDistEq.rfl

noncomputable def onlineCapped (n : ℕ) :
    ProbComp (((I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) ×
      ExtOut Out Proof) × ℕ) := do
  let (k,st,σ,log) ← X.onlineStart J A
  let nonce ← $ᵗ Nonce
  (fun r => (((k, log, nonce, Trace.fromLive σ S r.1.1),r.1.2),r.2)) <$>
    Trace.cappedReplay S X.slots q₂ n (phase2Prover A st σ nonce)

theorem onlineCapped_law (n : ℕ) :
    X.machineCapped Tape A q₂ n =ᵈ X.onlineCapped J A q₂ n :=
  EvalDistEq.bind (X.onlineStart_law J A s hs) fun _ => EvalDistEq.rfl

end Socket.Credential.Pair

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineHistory
import Socket.Credential.JointRecovery
import Socket.Credential.Budget

/-! # Forward unchanged public clients to a stateful private issuer
The setup samples one key and one private machine state before the
nonce. Neither the state nor the challenger log is passed to the public
client. The untrusted client can repeat a request after refusal. The
equality identifies the full encoded successful log, in sequence.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Machine I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


noncomputable def machineStart :=
  (do
    let k ← J.keyGen
    let t ← J.initial k
    let (st, σ, _, log) ← (simulateQ (J.phase k X.frame.enc X.frame.admits)
      (A.phase1 (I.pk k))).run ((fun _ => none), t, [])
    pure (k, st, σ, log) : ProbComp (I.Key × A.St × Cache H Chal × List (Fin L → Msg)))

omit [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Nonce] in
theorem machineStart_support
    (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    {z} (hz : z ∈ support (X.machineStart J A)) :
    (∃ l : List H, l.length ≤ q₁ ∧ ∀ h, (z.2.2.1 h).isSome → h ∈ l) ∧
    z.1 ∈ support J.keyGen ∧
    ∃ t ∈ support (J.initial z.1), ∃ last,
      J.History z.1 X.frame.enc X.frame.admits t last z.2.2.2 := by
  simp only [machineStart,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨k,hk,t,ht,⟨st,σ,last,log⟩,hp,rfl⟩ := hz
  obtain ⟨size,hist⟩ := J.prefixHistory k X.frame.enc X.frame.admits t (A.phase1 (I.pk k)) q₁
    ((isQueryBoundP_congr_pred fun i => by rcases i with (_ | _) | _ <;> rfl).mp (hq₁ _)) _ hp
  exact ⟨size,hk,t,ht,last,hist⟩

noncomputable def machineRecovery :
    ProbComp ((I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let (k,st,σ,log) ← X.machineStart J A
  let n ← $ᵗ Nonce
  (fun r => ((k,log,n,r.1),r.2)) <$> FirstAccepting.extract S X.slots q₂ (phase2Prover A st σ n)

noncomputable def machineTrial {W : Type}
    (attack : I.Public → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) W) :
    ProbComp (I.Key × W × List (Fin L → F)) := do
  let k ← J.keyGen
  let t ← J.initial k
  (fun r => (k,r.1,r.2.2)) <$> (simulateQ (J.signImpl k) (attack (I.pk k))).run (t,[])

theorem machineMap_world {W : Type} (report : ExtOut Out Proof → W) :
    machineTrial J (X.publicMap A q₂ report) =
      (fun z => (z.1.1, report z.1.2.2.2, z.1.2.1.map fun M => X.frame.enc ∘ M)) <$>
        X.machineRecovery J A q₂ := by
  simp only [machineTrial,publicMap,machineRecovery,machineStart,map_bind,bind_assoc,pure_bind]
  refine bind_congr fun k => bind_congr fun t => ?_
  have h := J.phaseWorld k X.frame.enc X.frame.admits (A.phase1 (I.pk k)) (fun _ => none) t []
  simp only [List.map_nil] at h
  simp only [forwarded,simulateQ_map,StateT.run_map,simulateQ_bind,StateT.run_bind,h,
    bind_map_left,map_bind]
  refine bind_congr fun ⟨st,σ,last,log⟩ => ?_
  simp only [Machine.signImpl_liftComp, bind_map_left, Functor.map_map]
  rfl

theorem machineRecovery_log (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    {z} (hz : z ∈ support (X.machineRecovery J A q₂)) :
    ∀ M ∈ z.1.2.1, X.frame.admits M ∧ ∃ before sig,
      (J.call z.1.1 before (X.frame.enc ∘ M)).1 = some sig := by
  simp only [machineRecovery,mem_support_bind_iff,support_map] at hz
  obtain ⟨⟨k,st,σ,log⟩,hs,n,_,r,_,rfl⟩ := hz
  obtain ⟨_,_,t,_,last,hist⟩ := X.machineStart_support J A q₁ hq₁ hs
  exact Machine.History.signed _ _ _ _ hist

end Socket.Credential.Pair

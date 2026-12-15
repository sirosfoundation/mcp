-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineJoint
import Socket.Credential.JointCapped

/-! # Bounded stateful-issuer clients
The clients use the same issuer oracle before the nonce. The integer
limit is shared across all of the subsequent phase-two search.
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


open FirstAccepting
variable (limit : ℕ)

noncomputable def machineLimited :
    ProbComp ((I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let (k,st,σ,log) ← X.machineStart J A
  let n ← $ᵗ Nonce
  (fun r => ((k,log,n,r.1),r.2)) <$> X.limitedPhase A q₂ limit st σ n

theorem machineLimitedMap_world {W : Type} (report : ExtOut Out Proof → W) :
    machineTrial J (X.limitedMap A q₂ limit report) =
      (fun z => (z.1.1, report z.1.2.2.2, z.1.2.1.map fun M => X.frame.enc ∘ M)) <$>
        X.machineLimited J A q₂ limit := by
  simp only [machineTrial,limitedMap,machineLimited,machineStart,map_bind,bind_assoc,pure_bind]
  refine bind_congr fun k => bind_congr fun t => ?_
  have h := J.phaseWorld k X.frame.enc X.frame.admits (A.phase1 (I.pk k)) (fun _ => none) t []
  simp only [List.map_nil] at h
  simp only [limitedForward,simulateQ_map,StateT.run_map,simulateQ_bind,StateT.run_bind,h,
    bind_map_left,map_bind]
  refine bind_congr fun ⟨st,σ,last,log⟩ => ?_
  simp only [Machine.signImpl_liftComp, bind_map_left, Functor.map_map]
  rfl

theorem machineLimited_law :
    X.machineLimited J A q₂ limit =ᵈ truncate limit <$> X.machineRecovery J A q₂ := by
  simp only [machineLimited,machineRecovery,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  rintro ⟨k,st,σ,log⟩
  apply EvalDistEq.bind_right
  intro nonce
  refine EvalDistEq.trans ((X.limitedPhase_law A q₂ limit st σ nonce).map _) ?_
  rw [Functor.map_map]
  refine EvalDistEq.of_forall_prEvent_eq fun pred => ?_
  rw [prEvent_map,prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z _ => ?_
  dsimp only [Function.comp_apply,RunLimit.clip,truncate]
  split <;> rfl

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]

noncomputable def machineLimitedTerms : ℝ≥0∞ :=
  machineForge J (X.limitedMap A q₂ limit X.authOut) +
    machineFail J (X.limitedMap A q₂ limit X.failOut) +
    pedAdv X.frame.pg ((fun z => X.conflictOut z.1.2.2.2) <$> X.machineLimited J A q₂ limit) +
    encAdv X.frame.enc ((fun z => collOut X.frame.enc X.frame.disclosed z.1.2.1 z.1.2.2.2) <$>
      X.machineLimited J A q₂ limit) +
    ∑ p, X.plugAdv p ((fun z => X.pluginOut p z.1.2.2.2) <$> X.machineLimited J A q₂ limit)

theorem machineLimitedMiss_le (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← X.machineLimited J A q₂ limit}[X.Miss binds z.1] ≤ X.machineLimitedTerms J A q₂ limit := by
  simp only [machineLimitedTerms,machineForge,machineFail,machineLimitedMap_world,pedAdv,encAdv,plugAdv,prEvent_map]
  refine (prEvent_mono_of_support _ _ (fun z =>
    let k := z.1.1
    let log := z.1.2.1
    let r := z.1.2.2.2
    IsForgery I k (X.authOut r) (log.map fun M => X.frame.enc ∘ M) ∨
    IsFailure I k (X.failOut r) ∨ X.ConflictWin r ∨
    ((collOut X.frame.enc X.frame.disclosed log r).1 ≠
       (collOut X.frame.enc X.frame.disclosed log r).2 ∧
     X.frame.enc (collOut X.frame.enc X.frame.disclosed log r).1 =
       X.frame.enc (collOut X.frame.enc X.frame.disclosed log r).2) ∨
    ∃ p, X.PluginWin p r) fun z hz hm => ?_).trans ?_
  · rw [support_eq_of_evalDistEq (X.machineLimited_law J A q₂ limit),support_map] at hz
    obtain ⟨z,hz,rfl⟩ := hz
    have issued := X.machineRecovery_log J A q₂ q₁ hq₁ hz
    have logs : (truncate limit z).1.2.1 = z.1.2.1 := by unfold truncate; split <;> rfl
    exact X.alternatives binds sound _ _ (fun M h => (issued M (logs ▸ h)).1) _ _ _ hm.1 hm.2
  · rw [add_assoc, add_assoc, add_assoc]
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

end Socket.Credential.Pair

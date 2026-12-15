-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineGame
import Socket.Credential.FiniteReports

/-! # Concrete reductions for the one-machine signing experiment
Both issuer challenges use the existing public clients with exactly
the existing issuance budgets. Local reports simulate a fresh copy of the
game, including a private state sampled from the specified setup law.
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


noncomputable def machineForge
    (attack : I.Public → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L)
      (Option ((Fin L → F) × I.Auth))) : ℝ≥0∞ :=
  Pr{let z ← machineTrial J attack}[IsForgery I z.1 z.2.1 z.2.2]

noncomputable def machineFail
    (attack : I.Public → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L)
      (Option I.Failure)) : ℝ≥0∞ :=
  Pr{let z ← machineTrial J attack}[IsFailure I z.1 z.2.1]

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]

noncomputable def machineReductions : ℝ≥0∞ :=
  machineForge J (X.forger A q₂) + machineFail J (X.reporter A q₂) +
    pedAdv X.frame.pg ((fun z => X.conflictOut z.1.2.2.2) <$> X.machineRecovery J A q₂) +
    encAdv X.frame.enc ((fun z => collOut X.frame.enc X.frame.disclosed z.1.2.1 z.1.2.2.2) <$>
      X.machineRecovery J A q₂) +
    ∑ p, X.plugAdv p ((fun z => X.pluginOut p z.1.2.2.2) <$> X.machineRecovery J A q₂)

theorem machineMiss_le (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← X.machineRecovery J A q₂}[X.Miss binds z.1] ≤ X.machineReductions J A q₂ := by
  simp only [machineReductions,machineForge,machineFail,forger,reporter,machineMap_world,
    pedAdv,encAdv,plugAdv,prEvent_map]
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
  · have issued := X.machineRecovery_log J A q₂ q₁ hq₁ hz
    exact X.alternatives binds sound _ _ (fun M h => (issued M h).1) _ _ _ hm.1 hm.2
  · rw [add_assoc, add_assoc, add_assoc]
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

variable [DecidableEq F] [DecidableEq G] [DecidableEq Msg]

noncomputable def machineScans : ℝ≥0∞ :=
  machineForge J (X.forger A q₂) + machineFail J (X.reporter A q₂) +
    pedAdv X.frame.pg ((fun z => X.scanPedersen z.1.2.2.2) <$> X.machineRecovery J A q₂) +
    encAdv X.frame.enc ((fun z => X.scanEncoding z.1.2.1 z.1.2.2.2) <$> X.machineRecovery J A q₂) +
    ∑ p, X.plugAdv p ((fun z => X.pluginOut p z.1.2.2.2) <$> X.machineRecovery J A q₂)

/-- The success events agree for each trace. This is a finite-search
refinement, with no assertion about the running time of the callbacks. -/
theorem machineScans_eq :
    X.machineScans J A q₂ = X.machineReductions J A q₂ := by
  have ped (ext : ExtOut Out Proof) :
      (∃ a b, X.scanPedersen ext = some (a,b) ∧ PedRel X.frame.pg a b) ↔
      ∃ a b, X.conflictOut ext = some (a,b) ∧ PedRel X.frame.pg a b := X.scanPedersen_win ext
  have enc (log : List (Fin L → Msg)) (ext : ExtOut Out Proof) :
      let a := X.scanEncoding log ext
      let b := collOut X.frame.enc X.frame.disclosed log ext
      (a.1 ≠ a.2 ∧ X.frame.enc a.1 = X.frame.enc a.2) ↔
      (b.1 ≠ b.2 ∧ X.frame.enc b.1 = X.frame.enc b.2) := X.scanEncoding_win log ext
  simp only [machineScans,machineReductions,pedAdv,encAdv,prEvent_map,ped,enc]

end Socket.Credential.Pair

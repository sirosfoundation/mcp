-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.StatelessGame
import Socket.Credential.MachineScans

/-! # Exact specialization for the capped programs and their reduction sums -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star Rewinding

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Issuance I R₁ R₂)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)





variable (limit : ℕ)

theorem statelessLimited :
    X.machineLimited J.toMachine A q₂ limit = X.limitedRun J A q₂ limit := by
  rw [machineLimited,statelessStart]
  simp only [limitedRun,limitedRunK,bind_assoc,pure_bind,map_bind,Functor.map_map]

theorem statelessCapped :
    X.machineCapped J.toMachine A q₂ limit = X.cappedRetained J A q₂ limit := by
  rw [machineCapped,statelessStart]
  simp only [cappedRetained,bind_assoc,pure_bind]

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]

theorem statelessReductions :
    X.machineReductions J.toMachine A q₂ = X.reductions J A q₂ := by
  rw [reductions, forgeAdv_eq, failAdv_eq]
  simp only [machineReductions,machineForge,machineFail,forger,reporter,machineMap_world,
    statelessRecovery,relater,collider,plugReporter,prEvent_map]

theorem statelessTerms :
    X.machineLimitedTerms J.toMachine A q₂ limit = X.limitedReductions J A q₂ limit := by
  simp only [machineLimitedTerms,machineForge,machineFail,machineLimitedMap_world,
    limitedReductions,forgeAdv,failAdv,limitedMap_world,statelessLimited]

end Socket.Credential.Pair

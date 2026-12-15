-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineSpecialization

/-! # Conservativity over the sampled, deterministic issuer
These are equalities of full experiments, before any projection or
conditioning on acceptance. The issuer has no hidden initial randomness
in this specialization. -/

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




omit [Inhabited Chal] [Fintype Chal] [DecidableEq Chal] [SampleableType Nonce] in
theorem statelessStart :
    X.machineStart J.toMachine A =
      (do
        let k ← J.keyGen
        let (st,σ,log) ← (simulateQ (phase1Impl (J.offer X.frame.enc X.frame.admits k))
          (A.phase1 (I.pk k))).run ((fun _ => none),[])
        pure (k,st,σ,log)) := by
  unfold machineStart
  apply bind_congr
  intro k
  have init : J.toMachine.initial k = pure () := rfl
  rw [init,pure_bind,J.samePrefix,bind_map_left]

omit [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] in
theorem statelessOriginal :
    X.machineOriginal J.toMachine A = X.original J A := by
  rw [machineOriginal,statelessStart]
  simp only [original,bind_assoc,pure_bind]

theorem statelessRetained :
    X.machineRetained J.toMachine A q₂ = X.retained J A q₂ := by
  rw [machineRetained,statelessStart]
  simp only [retained,bind_assoc,pure_bind]

theorem statelessRecovery :
    X.machineRecovery J.toMachine A q₂ = X.recovery J A q₂ := by
  rw [← machineRetained_extractor,statelessRetained,retained_extractor]

end Socket.Credential.Pair

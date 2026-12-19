-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PmLastStep
import DeviceBinding.SharpVecSupport

namespace DeviceBinding.DatePm.Last
open Socket Star AcceptedTranscript AcceptedTranscript.G2 OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N k : ℕ} (pm : PolynomialPseudonymPortConfig N k)
    (pg : PedGens BlsG1) (s : PolynomialPseudonymPortStatement k)
local notation "M" => Pseudonym.Openings BLSScalar k
local notation "T" => Pseudonym.First BlsG1 k
local notation "Pre" => Pseudonym.representation pg (pm.native s)

variable (σ : Table) (w m : Pseudonym.Openings BLSScalar k)

theorem support_step {z : Result k} (hz : z ∈ support (step pm pg s σ w m)) :
    (∀ j a, σ j = some a → z.2 j = some a) ∧
    (∀ j, j ≠ pm.payload s (Pre m) → z.2 j = σ j) ∧
    (if (Pre m).2 ≠ 0 then
       ∃ a, z.2 (pm.payload s (Pre m)) = some a ∧ z.1 = some (scalarAnswer a,shift w a m)
     else z = (none,σ)) := by
  unfold step at hz
  split at hz
  · rename_i h
    rw [ite_eq_left h]
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
    obtain ⟨⟨a,y⟩,ha,rfl⟩ := hz
    obtain ⟨atKey,prior,away⟩ := PSDate.Config.step_data _ _ ha
    exact ⟨prior,away,a,atKey,rfl⟩
  · rename_i h
    rw [support_pure,Set.mem_singleton_iff] at hz
    rw [ite_eq_right h,hz]
    exact ⟨fun _ _ ha => ha,fun _ _ => rfl,rfl⟩

end DeviceBinding.DatePm.Last

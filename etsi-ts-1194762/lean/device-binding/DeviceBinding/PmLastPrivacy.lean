-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PmLastStep
import Socket.Credential.FamilyResponse

/-! Privacy at the native PM port, including the stop and complete
cache. Equality between real witnesses permits arbitrary prior replies.
The simple public simulator here requires an untouched scope. -/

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

open Socket.Credential
variable (σ : Table) (w : Pseudonym.Openings BLSScalar k)

theorem consistent (ok : Pseudonym.ValidWitness pg (pm.native s) w) :
    Response.Consistent Pre (rebuild pm pg s) (shift w) :=
  fun c m => Pseudonym.recompute_honest pg (pm.native s) w m ok (scalarAnswer c)

theorem reorder :
    real pm pg s σ w =ᵈ ($ᵗ FieldWord >>= fun c =>
      Response.play Pre (shift w) (reply pm s σ c) (finish pm s σ)) := by
  refine EvalDistEq.trans (EvalDistEq.bind_right ($ᵗ M) (step_law pm pg s σ w)) ?_
  exact EvalDistEq.bind_bind_swap _ _ _

theorem two (u : M) (ok : Pseudonym.ValidWitness pg (pm.native s) w)
    (other : Pseudonym.ValidWitness pg (pm.native s) u) :
    real pm pg s σ w =ᵈ real pm pg s σ u := by
  refine (reorder pm pg s σ w).trans (EvalDistEq.trans ?_ (reorder pm pg s σ u).symm)
  exact EvalDistEq.bind_right _ fun c =>
    Response.two Pre (rebuild pm pg s) (shift w) (shift u) (reply pm s σ c)
      (consistent pm pg s w ok) (consistent pm pg s u other) (finish pm s σ)

noncomputable def simulate : ProbComp (Result k) := do
  let c ← $ᵗ FieldWord
  let m ← $ᵗ M
  finish pm s σ (rebuild pm pg s c m) c m

theorem clear (ok : Pseudonym.ValidWitness pg (pm.native s) w)
    (fresh : ∀ t, σ (pm.payload s t) = none) :
    real pm pg s σ w =ᵈ simulate pm pg s σ := by
  refine (reorder pm pg s σ w).trans ?_
  unfold simulate
  refine EvalDistEq.bind_right _ fun c => ?_
  have eq : reply pm s σ c = fun _ => c := by funext t; simp [reply,fresh]
  rw [eq]
  exact Response.fresh Pre (rebuild pm pg s) (shift w)
    (consistent pm pg s w ok) c (finish pm s σ)

end DeviceBinding.DatePm.Last

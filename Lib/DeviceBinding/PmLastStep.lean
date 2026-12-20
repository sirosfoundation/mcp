-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePmMembers
import DeviceBinding.SharpVecComplete

/-! A native predicate block with a possibly occupied tagged table.
The failed mask makes no query. Cached replies are reused unchanged. -/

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

abbrev Table := Cache ByteArray FieldWord
abbrev Result (k : ℕ) := Option (Nym k) × Table
def shift (w : M) (c : FieldWord) := Pseudonym.responseShift (scalarAnswer c) w
noncomputable def rebuild (c : FieldWord) (m : M) :=
  (pm.fs pg).firstMsg s (scalarAnswer c,m)
variable (σ : Table) (w : Pseudonym.Openings BLSScalar k)
def step (m : M) : ProbComp (Result k) :=
  if (Pre m).2 ≠ 0 then do
    let a ← (roStep (pm.payload s (Pre m))).run σ
    pure (some (scalarAnswer a.1,shift w a.1 m),a.2)
  else pure (none,σ)

noncomputable def real : ProbComp (Result k) :=
  $ᵗ M >>= step pm pg s σ w

def reply (a : FieldWord) (t : T) : FieldWord :=
  (σ (pm.payload s t)).getD a

def finish (t : T) (c : FieldWord) (m : M) : ProbComp (Result k) :=
  if t.2 ≠ 0 then
    pure (some (scalarAnswer c,m),Function.update σ (pm.payload s t) (some c))
  else pure (none,σ)

theorem step_law (m : M) :
    step pm pg s σ w m =ᵈ ($ᵗ FieldWord >>= fun a =>
      let c := reply pm s σ a (Pre m)
      finish pm s σ (Pre m) c (shift w c m)) := by
  by_cases good : (Pre m).2 ≠ 0
  · rw [step,ite_eq_left good]
    cases old : σ (pm.payload s (Pre m)) with
    | none =>
      rw [roStep_run_fresh _ _ old,bind_map_left]
      simp only [reply,finish,old,Option.getD_none,ite_eq_left good]
      exact EvalDistEq.rfl
    | some c =>
      have hit : (roStep (pm.payload s (Pre m))).run σ = pure (c,σ) := by
        simp [roStep,StateT.run_bind,StateT.run_get,old]
      have id : Function.update σ (pm.payload s (Pre m)) (some c) = σ := by
        rw [← old,Function.update_eq_self]
      rw [hit,pure_bind]
      simp only [reply,finish,old,Option.getD_some,ite_eq_left good,id]
      exact (OracleComp.EvalDistEq.bind_const ($ᵗ FieldWord) _).symm
  · simp only [step,finish,ite_eq_right good]
    exact (OracleComp.EvalDistEq.bind_const ($ᵗ FieldWord) _).symm

end DeviceBinding.DatePm.Last

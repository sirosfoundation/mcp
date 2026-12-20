-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowSingle

/-! Native pseudonym read on an empty cache followed by a public insertion into the old cache. A mask refusal writes nothing on this tag. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {N k : ℕ} (pm : PolynomialPseudonymPortConfig N k)
    (pg : PedGens BlsG1) (s : PolynomialPseudonymPortStatement k)
    (τ : Last.Table) (w : Pseudonym.Openings BLSScalar k)
local notation "U" => (fun _ : ByteArray => (none : Option FieldWord))
local notation "M" => Pseudonym.Openings BLSScalar k
local notation "Pre" => Pseudonym.representation pg (pm.native s)
local notation "A" => pm.payload s

noncomputable def last (z : Last.Result k) : Last.Result k :=
  match z.1 with
  | none => (none,τ)
  | some proof =>
    let j := A ((pm.fs pg).firstMsg s proof)
    if (τ j).isSome then (none,τ)
    else (some proof,Function.update τ j (z.2 j))

theorem lastLaw (ok : Pseudonym.ValidWitness pg (pm.native s) w)
    (free : ∀ a, τ (A a) = none) :
    last pm pg s τ <$> Last.real pm pg s U w = Last.real pm pg s τ w := by
  rw [Last.real,Last.real,map_bind]
  apply congrArg
  funext m
  by_cases keep : (Pre m).2 ≠ 0
  · rw [Last.step,Last.step,ite_eq_left keep,ite_eq_left keep,
      roStep_run_fresh _ _ (free _),roStep_run_fresh _ U rfl,map_bind,bind_map_left,bind_map_left]
    apply congrArg
    funext a
    have eq := Pseudonym.recompute_honest pg (pm.native s) w m ok (scalarAnswer a)
    change (pm.fs pg).firstMsg s (scalarAnswer a,Pseudonym.responseShift (scalarAnswer a) w m) = Pre m at eq
    simp only [map_pure,last,Last.shift,eq,free,Option.isSome_none,Bool.false_eq_true,ite_false,
      Function.update_self]
  · simp only [Last.step,ite_eq_right keep,map_pure]
    rfl

end DeviceBinding.SharpVec.WithPm.OnePass

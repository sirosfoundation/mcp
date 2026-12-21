-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Verify.Resources
import Verify.Budget

/-! A public choice of operators. An optional verification sees only
the public strategy state between completed holder actions. A refusal of
service at the cap is distinct from a negative verification. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

inductive Move (L N D k n users : ℕ) (Raw S : Type) where
  | holder (a : Action L N D k n users Raw S)
  | verify (pick : S → ProbComp (Option (Query L N D k) × S)) (hear : S → Option Bool → S)

structure Agenda (L N D k n users : ℕ) (Raw S : Type) where
  owner : Fin n → Fin users
  actions : List (Move L N D k n users Raw S)
  first : S
  cap : Port.Caps
  checks : ℕ

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
variable [DecidableEq (Address L N D)] {n users : ℕ} {S : Type}
    (a : Agenda L N D k n users Raw S)
local notation "Ch" => channel p pm pol
local notation "Mem" => Memory n users S
local notation "V" => check p hash pm x
local notation "Exit" => (fun t : Mem => Memory.publicState t)

noncomputable def lower (owner : Fin n → Fin users) : Move L N D k n users Raw S →
    List (Instruction Ch (Query L N D k) n Mem)
  | .holder action => (packet p pm pol owner action).map .ordinary
  | .verify pick hear =>
      [.ask (fun z => (fun r => (r.1,{z with publicState := r.2})) <$> pick z.publicState)
        (fun z b => {z with publicState := hear z.publicState b})]

noncomputable def instructions := a.actions.flatMap (lower p pm pol a.owner)
def augmented (c : Port.Caps) (v : ℕ) := {c with reads := c.reads + 4*v}
def firstState := Port.start Ch n (initial (n:=n) (h:=users) a.first a.cap.corruptions)
  (fun _ => none) (augmented a.cap a.checks)

noncomputable def plan :=
  Instruction.render V (instructions p pm pol a) a.checks (firstState p pm pol a)

noncomputable def reporter : Code L N D k Raw S :=
  compile p pm pol Exit (instructions p pm pol a) a.checks (forget p pm pol (firstState p pm pol a))

theorem call_bound :
    Code.budget (reporter p pm pol a) (a.cap.issues + a.cap.corruptions) a.checks :=
  compile_safe p pm pol Exit (instructions p pm pol a) a.checks (forget p pm pol (firstState p pm pol a))

theorem grows (setup : Setup p x) : Instruction.Grows V (world p hash pm cyclic x pol setup) :=
  fun i t b h y hy => check_size p hash pm x i t b h y hy

noncomputable def execute :=
  Tree.play (sign p x pol) (actual p hash pm cyclic x pol) Tree.snapshot
    (plan p hash pm x pol a) (fun _ => none) []
noncomputable def before :=
  Tree.charge (sign p x pol) (actual p hash pm cyclic x pol)
    (fun _ q => (occupied q.2 : ℝ≥0∞) / blsOrder) (plan p hash pm x pol a) (fun _ => none)

def space := (a.cap.reads + 4*a.checks) + 4 * a.cap.shows
noncomputable def maximum :=
  ((a.cap.shows * (a.cap.reads + 4*a.checks) + 4 * a.cap.shows.choose 2 : ℕ) : ℝ≥0∞) / blsOrder
theorem resources (setup : Setup p x) :
    before p hash pm cyclic x pol a ≤ maximum a ∧
    ∀ z ∈ support (execute p hash pm cyclic x pol a), CacheSize z.1.2.1 (space a) ∧
      MultiUser.Proven (sign p x pol) z.2 := by
  have H := Instruction.resources V (world p hash pm cyclic x pol setup)
    (instructions p pm pol a) a.checks (initial a.first a.cap.corruptions)
    (fun _ => none) (augmented a.cap a.checks) (grows p hash pm cyclic x pol setup)
    ⟨[],le_rfl,fun _ h => by contradiction⟩
  exact H

end DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager

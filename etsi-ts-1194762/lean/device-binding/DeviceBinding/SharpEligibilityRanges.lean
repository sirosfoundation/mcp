-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecExampleCoins

/-! Two separate requests for the same signed coordinate. False requests
the inclusive interval [0,1] and true requests [2,3]. The public parameter
bytes distinguish the contexts in this typed fixture. The issuer, bases,
domain, policy, signing input and the actual signing draw are unchanged. -/

namespace DeviceBinding.SharpVec.Honest.Example.Ranges
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def window : Bool → DateRangePortConfig 2
  | false => ⟨{ date.context with params := ⟨[0,0,0,0,0,0,0,1],by decide⟩ },
      1,0,1,by decide,by decide⟩
  | true => ⟨{ date.context with params := ⟨[0,0,0,2,0,0,0,3],by decide⟩ },
      1,2,3,by decide,by decide⟩

theorem contexts :
    (window false).context.params ≠ (window true).context.params ∧
    ((window false).lo,(window false).hi) = (0,1) ∧
    ((window true).lo,(window true).hi) = (2,3) ∧
    ∀ q, (window q).position = 1 ∧ layout.pos (window q).position = 3 := by
  refine ⟨by decide,rfl,rfl,?_⟩
  intro q
  cases q <;> exact ⟨rfl,rfl⟩

def Allows (q : Bool) (m : Fin 5 → BLSScalar) : Prop :=
  (window q).lo ≤ (m 3).val ∧ (m 3).val ≤ (window q).hi

theorem allows_iff (q side : Bool) : Allows q (raw side) ↔ q = side := by
  unfold Allows
  cases q <;> cases side <;> decide

variable (b : SharpDate.Fixture.Basis) (q : Bool)

def profile : Registration 5 2 2 BLSScalar := { registration b with date := fun _ => window q }

variable (k : BLSScalarˣ)
local notation "R" => profile b q
local notation "P" => Registration.parameters (profile b q) k
local notation "O" => Registration.parameters (registration b) k

theorem installed :
    (P).issuer = (O).issuer ∧ (P).domain = (O).domain ∧ (P).bases = (O).bases ∧
    (P).layout = layout ∧ (R).policy P = policy ∧ (P).date = window q ∧
    (P).layout.pos (P).date.position = 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,(contexts.2.2.2 q).2⟩

theorem coordinate (m : Fin 5 → BLSScalar) : selected P m = m 3 :=
  congrArg m (installed b q k).2.2.2.2.2.2

theorem same_issue (m : Fin 5 → BLSScalar) (pk : BlsG1) (e : BLSScalar) :
    issue P k ((R).policy P) m pk e = issue O k policy m pk e := rfl

variable (side : Bool)
local notation "M" => raw side
local notation "H" => point b side

theorem signing (e : BLSScalar) :
    issue P k policy M H e = none ↔ (k : BLSScalar) + e = 0 :=
  issue_iff O k policy M H (secret side) ((registration b).setup k)
    (admitted b side _ ((registration b).installed k)) e

theorem admissible_iff :
    Admissible P policy M H (secret side) ↔ q = side := by
  rw [← allows_iff q side]
  have h := admitted b side _ ((registration b).installed k)
  constructor
  · intro ok
    have low := ok.lower
    have high := ok.upper
    rw [coordinate b q k] at low high
    exact ⟨low,high⟩
  · intro range
    refine ⟨h.admits,h.holder,h.point,h.numerator,?_,?_⟩
    · rw [coordinate b q k]
      exact range.1
    · rw [coordinate b q k]
      exact range.2

theorem ready_iff (e : BLSScalar) {a : Entry 5 BLSScalar} (issued : issue O k policy M H e = some a) :
    Ready P (credential (secret side) a.input a.reply) k ↔ q = side := by
  constructor
  · intro ready
    obtain ⟨eq,_⟩ := ready_of_issue O k policy M H (secret side) ((registration b).setup k)
      (admitted b side _ ((registration b).installed k)) e issued
    have low := ready.lower
    have high := ready.upper
    rw [coordinate b q k,eq] at low high
    exact (allows_iff q side).mp ⟨low,high⟩
  · intro eq
    exact (ready_of_issue P k policy M H (secret side) ((R).setup k)
      ((admissible_iff b q k side).mpr eq) e issued).2

/-- Each holder has a single actual successful row shared across the
two verifier requests. Readiness is evaluated for that very credential. -/
theorem one_signature :
    ∃ a : Entry 5 BLSScalar, issue O k policy M H 0 = some a ∧
      ∀ which, let p := (profile b which).parameters k
        issue p k policy M H 0 = some a ∧ Logged p k policy M H a ∧
        (Ready p (credential (secret side) a.input a.reply) k ↔ which = side) := by
  obtain ⟨a,yes,logged⟩ := available b k side
  exact ⟨a,yes,fun which => ⟨yes,logged,ready_iff b which k side 0 yes⟩⟩

end DeviceBinding.SharpVec.Honest.Example.Ranges

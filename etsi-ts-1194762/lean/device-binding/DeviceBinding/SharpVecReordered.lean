-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecExampleLive

/-! Reverse both lists and put DATE on the first commitment. The
original signature is retained. The public front and all three
queries are computed at the new layout. No equality of the old
and new context, proof bytes or oracle transcript is required. -/

namespace DeviceBinding.SharpVec.Honest.Example.Reordered
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec (Layout commits)
open Online OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def order : Layout 5 2 2 :=
  ⟨![3,2],by decide,![1,0],by decide,by
    intro j h k
    revert k h j
    decide⟩

def first : DateRangePortConfig 2 := { date with position := 0 }

def flip : Fin 2 → Fin 2 := ![1,0]

theorem positions :
    order.pos = layout.pos ∘ flip ∧ order.rev = layout.rev ∘ flip ∧
    first.position ≠ date.position ∧ order.pos first.position = layout.pos date.position ∧
    order.pos first.position = 3 := by
  refine ⟨?_,?_,by decide,rfl,rfl⟩ <;> funext i <;> fin_cases i <;> rfl

variable (b : SharpDate.Fixture.Basis) (side : Bool)
local notation "P" => config b
local notation "W" => walletCredential b side

def replacement : Config 5 2 2 := { config b with layout := order, date := first }
local notation "Q" => replacement b

theorem projections (rho : Fin 2 → BLSScalar) :
    raw side ∘ order.rev = raw side ∘ layout.rev ∘ flip ∧
    raw side ∘ order.rev ≠ raw side ∘ layout.rev ∧
    commits (Q).bases order (raw side) (rho ∘ flip) =
      commits (P).bases layout (raw side) rho ∘ flip ∧
    selected Q (raw side) = selected P (raw side) ∧
      (rho ∘ flip) first.position = rho date.position := by
  refine ⟨?_,?_,?_,rfl,rfl⟩
  · funext i
    fin_cases i <;> rfl
  · intro h
    exact (by cases side <;> decide :
      (raw side ∘ order.rev) 0 ≠ (raw side ∘ layout.rev) 0) (congrFun h 0)
  · funext i
    fin_cases i <;> rfl

theorem readied : Ready Q W 1 := by
  have h := ready b side
  have s := setup b
  exact ⟨⟨s.key,s.issuerBase,s.holderBase,s.distinct,s.issuer⟩,h.issued,h.holder,h.lower,h.upper⟩

def reordered (t : SharpDate.Tape date) : Draw Q :=
  ⟨(tape b t).t,(tape b t).rho ∘ flip,t⟩

theorem retained (n : PluginNonce) (hash : Digest 5 2 2)
    (t : SharpDate.Tape date) (H : Address 5 2 2 → FieldWord) :
    ∃ a, issue P 1 policy (raw side) (point b side) 0 = some a ∧
      issue Q 1 policy (raw side) (point b side) 0 = some a ∧
      credential (secret side) a.input a.reply = W ∧
      opening Q W (reordered b t) = opening P W (tape b t) ∧
      verify Q n hash H 1 (wallet Q n hash b.cyclic W (reordered b t) H) = true := by
  obtain ⟨a,yes,eq⟩ := obtained b side
  refine ⟨a,yes,yes,eq,rfl,complete _ _ _ _ _ _ _ _ (readied b side) ?_⟩
  obtain ⟨h,f⟩ := of_decide_eq_true (kept b side t)
  apply decide_eq_true
  refine ⟨h,fun i => ?_⟩
  fin_cases i
  · exact f 1
  · exact f 0

variable [DecidableEq (Address 5 2 2)] (hash : Digest 5 2 2) (nonce : ProbComp PluginNonce)
  (prior : Table 5 2 2)

theorem release :
    Pr{let z ← trial Q hash b.cyclic 1 policy (raw side) (point b side) (secret side) nonce prior}[Success Q hash 1 policy (raw side) (point b side) z] = (1 - fee) ^ 4 := by
  have h := ok b side
  exact success_exact _ _ _ _ _ _ _ _ _ _ (readied b side).setup
    ⟨h.admits,h.holder,h.point,h.numerator,h.lower,h.upper⟩

end DeviceBinding.SharpVec.Honest.Example.Reordered

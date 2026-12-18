-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecRegistration
import DeviceBinding.SharpVecCommon
import DeviceBinding.SharpDateFixture

/-! Functional vector instance on the earlier related-generator basis.
Coordinates are zero-based. Reveal 0 and 1, commit 2 and 3, check DATE
on the second commitment, and leave signed coordinate 4 unselected.
Both holders change all three hidden coordinates. No binding or issuer
security conclusion is drawn from these deliberately related bases. -/

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec (Layout signedPoint sum)
open Online

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def layout : Layout 5 2 2 :=
  ⟨![2,3],by decide,![0,1],by decide,by
    intro j h k
    revert k h j
    decide⟩

def date : DateRangePortConfig 2 :=
  ⟨SharpDate.Fixture.request.context,1,0,3,by decide,by decide⟩

def policy : Policy 5 BLSScalar :=
  ⟨fun m _ => decide ((m 3).val ≤ 3),id⟩

def raw (side : Bool) : Fin 5 → BLSScalar :=
  if side then ![1,2,4,2,8] else ![1,2,3,1,7]

def secret (side : Bool) : BLSScalar := if side then 2 else 1

theorem coordinates : List.ofFn layout.pos = [2,3] ∧ List.ofFn layout.rev = [0,1] ∧
    layout.pos date.position = 3 ∧ (4 : Fin 5) ∉ List.ofFn layout.pos ∧
    (4 : Fin 5) ∉ List.ofFn layout.rev := by decide

theorem equal : raw false ∘ layout.rev = raw true ∘ layout.rev := by
  funext i
  fin_cases i <;> rfl

theorem distinct (i : Fin 5) (hidden : i.val ≥ 2) : raw false i ≠ raw true i := by
  fin_cases i
  · exact False.elim ((by decide : ¬ ((0 : Fin 5).val ≥ 2)) hidden)
  · exact False.elim ((by decide : ¬ ((1 : Fin 5).val ≥ 2)) hidden)
  all_goals decide

variable (b : SharpDate.Fixture.Basis)

def point (side : Bool) : BlsG1 := secret side • b.g

def holder (side : Bool) : Common.Holder 5 BLSScalar :=
  ⟨raw side,point b side,secret side⟩

def registration : Registration 5 2 2 BLSScalar where
  issuerBase := (4 : BLSScalar) • b.g
  holderBase := b.g
  attributeBase := fun i => (![5,6,7,8,9] i : BLSScalar) • b.g
  layout _ := layout
  date _ := date
  pg := SharpDate.Fixture.gens b
  constantPoint _ := (2 : BLSScalar) • b.g
  domain _ := [35,5]
  policy _ := policy
  issuer_ne := smul_ne_zero (by decide : (4 : BLSScalar) ≠ 0) b.nz
  holder_ne := b.nz
  distinct := by
    intro he
    exact (by decide : (4 : BLSScalar) ≠ 1) (b.cyclic.injective (he.trans (one_smul _ _).symm))
  cyclic := b.cyclic

def config : Config 5 2 2 := (registration b).parameters 1

theorem setup : Setup (config b) 1 := (registration b).setup 1

theorem separate : point b false ≠ point b true := by
  intro eq
  exact (by decide : (1 : BLSScalar) ≠ 2) (b.cyclic.injective eq)

variable (side : Bool)
local notation "P" => config b
local notation "R" => registration b
local notation "M" => raw side
local notation "H" => point b side

theorem numerator_eq :
    signedPoint (P).bases H M = (if side then (137 : BLSScalar) else 112) • b.g := by
  unfold signedPoint sum
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (2 : BLSScalar) • b.g + (secret side) • b.g +
    (raw side 0 • ((5 : BLSScalar) • b.g) + (raw side 1 • ((6 : BLSScalar) • b.g) +
      (raw side 2 • ((7 : BLSScalar) • b.g) + (raw side 3 • ((8 : BLSScalar) • b.g) +
        raw side 4 • ((9 : BLSScalar) • b.g))))) = _
  cases side <;> simp [raw,secret] <;> module

theorem ok : Admissible P policy M H (secret side) := by
  refine ⟨?_,?_,rfl,?_,Nat.zero_le _,?_⟩
  · cases side <;> rfl
  · cases side <;> decide
  · change signedPoint (P).bases H M ≠ 0
    rw [numerator_eq]
    exact smul_ne_zero (by cases side <;> decide) b.nz
  · change (raw side 3).val ≤ 3
    cases side <;> decide

theorem admitted (p : Config 5 2 2) (installed : (R).Installed p) :
    Common.Cleared p ((R).policy p) (holder b side) := by
  obtain ⟨k,_,rfl⟩ := ((R).installed_iff p).mp installed
  have h := ok b side
  exact ⟨h.admits,h.holder,h.point,h.numerator,h.lower,h.upper⟩

def walletCredential : Credential 5 :=
  ⟨signedPoint (P).bases H M,0,secret side,M⟩

theorem obtained :
    ∃ a, issue P 1 policy M H 0 = some a ∧
      credential (secret side) a.input a.reply = walletCredential b side := by
  have req := request_eq P 1 policy M H (secret side) (setup b) (ok b side)
  have gen : sign (P).bases 1 (H,policy.encode ∘ M) 0 =
      some (signedPoint (P).bases H M,0) := by
    unfold sign
    rw [ite_eq_right (not_or.mpr ⟨by simp,(ok b side).numerator⟩)]
    simp
    rfl
  refine ⟨⟨(P).issuer,(P).domain,M,(H,policy.encode ∘ M),(signedPoint (P).bases H M,0)⟩,?_,rfl⟩
  simp [issue,req,gen]

theorem ready : Ready P (walletCredential b side) 1 := by
  obtain ⟨a,ha,eq⟩ := obtained b side
  rw [← eq]
  exact (ready_of_issue P 1 policy M H (secret side) (setup b) (ok b side) 0 ha).2

end DeviceBinding.SharpVec.Honest.Example

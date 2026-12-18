-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecChecked
import DeviceBinding.SharpVecNativeDate

/-! A single DATE obligation, independent of how a credential proves
authentication. The input is the actual core result on the original
packet and the local pair for the selected commitment. There is no
issuance premise or advance agreement on the opening or range. -/

namespace DeviceBinding.DateComparison.Native
open AcceptedTranscript AcceptedTranscript.G2 Star Socket Socket.Credential
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false

abbrev Op := BLSScalar × BLSScalar
abbrev Reading := SharpDate.ReaderReuse.Result

/-- Evidence is computed from the two actual returns. A different
opening incurs the equation for their difference. -/
def evidence (op : Op) : Reading → Option Op
  | .inr e => some e
  | .inl ([z],_) => if op = z then none else some (op.1 - z.1, op.2 - z.2)
  | .inl _ => none

def Relation (pg : PedGens BlsG1) (e : Op) : Prop :=
  e.1 ≠ 0 ∧ e.1 • pg.Y0 + e.2 • pg.Y1 = 0

variable {N : ℕ} (d : DateRangePortConfig N) (pg : PedGens BlsG1)
    (s : DateRangePortStatement) (left right : SharpDate.DateProof)

def Agrees (op : Op) (r : Reading) : Prop :=
  r = .inl ([op], (op.1.val,op.2)) ∧ d.lo ≤ op.1.val ∧ op.1.val ≤ d.hi

theorem read_or_relation (nz : pg.Y1 ≠ 0) (op : Op)
    (opened : Opens pg s.commitment op) (pair : (d.fs pg).TranscriptPair s left right) :
    let r : Reading := d.extract pg s left right
    (evidence op r = none ∧ Agrees d op r) ∨
      ∃ e, evidence op r = some e ∧ Relation pg e := by
  intro r
  rcases SharpVec.Keyed.reader_cases d pg s left right pair with ⟨z,h,hz,lo,hi⟩ | ⟨e,h,test⟩
  · change r = .inl ([z],(z.1.val,z.2)) at h
    rw [h]
    by_cases same : op = z
    · subst z
      exact .inl ⟨by simp [evidence],rfl,lo,hi⟩
    · have diff := Frame.different_messages nz opened hz same
      exact .inr ⟨(op.1-z.1,op.2-z.2),by simp [evidence,same],sub_ne_zero.mpr diff,
        (pedRel_of_opens opened hz same).2⟩
  · change r = .inr e at h
    exact .inr ⟨e,by rw [h]; rfl,test⟩

variable {L P : ℕ} {Msg Out : Type} {I : Scheme BLSScalar L}
    (X : Frame I BlsG1 Msg Out P) (k : I.Key) (o : Out)

/-- The successful branch names the signed index and the exact opening
in the ordered list. No predicate is required of the issuer. -/
def Outcome (index : Fin L) (result : I.Result) (r : Reading) : Prop :=
  X.BoundTo k o ∧ X.CoreHolds k o result ∧
  ∀ v, result = .inl v → ∃ t : BLSScalar,
    let op := (v.values index,t)
    v.ops[d.position.val]? = some op ∧ Opens X.pg s.commitment op ∧
    ((evidence op r = none ∧ Agrees d op r) ∨
      ∃ e, evidence op r = some e ∧ Relation X.pg e)

/-- Only the two positional lookups in the original packet depend on
the layout. The selected opening is derived from core authentication. -/
theorem at_signed_position (index : Fin L) (result : I.Result)
    (bound : X.BoundTo k o) (checked : X.CoreHolds k o result)
    (slot : (X.indices o)[d.position.val]? = some index)
    (point : (X.commitments o)[d.position.val]? = some s.commitment)
    (nz : X.pg.Y1 ≠ 0) (pair : (d.fs X.pg).TranscriptPair s left right) :
    Outcome d s X k o index result (d.extract X.pg s left right) := by
  refine ⟨bound,checked,?_⟩
  rintro v rfl
  obtain ⟨opens,values,_⟩ := checked
  obtain ⟨ht,hc⟩ := List.getElem?_eq_some_iff.mp point
  obtain ⟨len,each⟩ := List.forall₂_iff_get.mp opens
  have ho : d.position.val < v.ops.length := len ▸ ht
  have atCell := each d.position.val ht ho
  simp only [List.get_eq_getElem,hc] at atCell
  have eq := congrArg (fun l : List BLSScalar => l[d.position.val]?) values
  simp only [List.getElem?_map,slot,List.getElem?_eq_getElem ho,Option.map_some,
    Option.some.injEq] at eq
  have exactOp : v.ops[d.position.val] = (v.values index,v.ops[d.position.val].2) :=
    Prod.ext eq rfl
  refine ⟨v.ops[d.position.val].2,?_⟩
  dsimp only
  rw [← exactOp]
  exact ⟨List.getElem?_eq_getElem ho,atCell,
    read_or_relation d X.pg s left right nz _ atCell pair⟩

end DeviceBinding.DateComparison.Native

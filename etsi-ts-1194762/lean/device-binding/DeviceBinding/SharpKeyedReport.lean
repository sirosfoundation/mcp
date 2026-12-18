-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpKeyedFrame

/-! A single public output map on actual siblings. Its certificate records
the value, both secrets read from the core and the commitment blinding.
Scoring uses the designated key. No issuance log or enrollment policy is
needed to produce or classify a credential. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Opening := BLSScalar × BLSScalar

inductive Report
  | credential (w : Credential) (rho : BLSScalar)
  | exceptional (e : Evidence BLSScalar)
  | relation (e : Opening)

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (o : Packet) (s : Replay.Siblings)
local notation "F" => front p d n hash (Packet.points o)
local notation "W" => read (Packet.validity o) (Replay.Siblings.validity s)
local notation "V" => recovered p d n hash o (Replay.Siblings.validity s) (Replay.Siblings.holder s)
local notation "D" => d.extract p.pg (Front.dateView F) (Packet.date o) (Replay.Siblings.date s)

def PedTest (e : Opening) : Prop :=
  e.1 ≠ 0 ∧ e.1 • p.pg.Y0 + e.2 • p.pg.Y1 = 0

def compareOpenings (w : Credential) (rho : BLSScalar) (z : Opening) : Report :=
  if (w.value,rho) = z then .credential w rho
  else .relation (w.value - z.1,rho - z.2)

/-- The only two inputs computed by the proof readers are the independent
core return and the native DATE return. All other inputs are public. -/
def report : Report :=
  match core p d n hash o s with
  | .inr e => .exceptional e
  | .inl v =>
    match D with
    | .inr e => .relation e
    | .inl (ops,_) =>
      compareOpenings ⟨v.witness.tag, v.witness.exponent, v.witness.holder, v.values 0⟩
        (v.ops.headD (0,0)).2 (ops.headD (0,0))

variable (x : BLSScalar)

structure Valid (w : Credential) (rho : BLSScalar) : Prop where
  actual : w = V
  blinding : rho = opening W
  signed : Issued p w x
  point : holderPoint (F).statement W = w.holder • p.holderBase
  opens : Opens p.pg o.points.commitment (w.value,rho)
  date : D = .inl ([(w.value,rho)],(w.value.val,rho))
  lower : d.lo ≤ w.value.val
  upper : w.value.val ≤ d.hi

def Checked : Report → Prop
  | .exceptional e => (profile p).tests p.issuer e
  | .relation e => PedTest p e
  | .credential w rho => Valid p d n hash o s x w rho

/-- On success, the DATE return is exactly the same message and blinding,
and the recovered holder scalar is for the unblinded point in the signed
numerator. A mismatch pays a tested relation, never an omitted branch. -/
theorem report_checked (words : Replay.Words)
    (ok : Replay.Accepted p d n hash x (o,words))
    (pairs : Replay.Native p d n hash o s) (nonzero : p.pg.Y1 ≠ 0) :
    Checked p d n hash o s x (report p d n hash o s) := by
  obtain ⟨key,gate,_⟩ := accepted_key p d n hash o (Replay.oracle (o,words)) x ok
  have exc : ∀ e, core p d n hash o s = .inr e → (profile p).tests p.issuer e := by
    intro e eq
    have hc := (installation p d n hash s x (o,words) ok pairs).2.1
    change (frame p d n hash).CoreHolds x o (core p d n hash o s) at hc
    rw [eq] at hc
    change p.issuer = x • p.issuerBase at key
    rw [key]
    exact hc
  by_cases r₁ : W 1 = 0
  · have eq : core p d n hash o s = .inr (.inl (W 0)) := by
      unfold core reader
      rw [ite_eq_left r₁]
      rfl
    unfold report
    rw [eq]
    exact exc _ eq
  by_cases r₃ : W 2 = 0
  · have eq : core p d n hash o s = .inr (.inr ((V).holder,(V).value)) := by
      unfold core reader
      rw [ite_eq_right r₁, ite_eq_left r₃]
      rfl
    unfold report
    rw [eq]
    exact exc _ eq
  have eq : core p d n hash o s =
      .inl (vector (F).statement o.validity s.validity o.holder s.holder) := by
    unfold core reader
    rw [ite_eq_right r₁, ite_eq_right r₃]
    rfl
  obtain ⟨issued,point,opens⟩ :=
    recovered_issued p d n hash o s.validity s.holder (Replay.oracle (o,words))
      x ok pairs.validity pairs.holder r₁ r₃
  unfold report
  rw [eq]
  rcases reader_cases d p.pg (F).dateView o.date s.date pairs.datePair with
    ⟨z,h,op,lo,hi⟩ | ⟨e,h,test⟩
  · rw [h]
    change Checked p d n hash o s x (compareOpenings V (opening W) z)
    unfold compareOpenings
    split
    next same =>
      subst z
      exact ⟨rfl,rfl,issued,point,opens,h,lo,hi⟩
    next diff =>
      have ne := Frame.different_messages nonzero opens op diff
      exact ⟨sub_ne_zero.mpr ne, (pedRel_of_opens opens op diff).2⟩
  · rw [h]
    exact test

end DeviceBinding.SharpDate.Keyed

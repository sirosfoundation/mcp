-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateRecovered
import DeviceBinding.SharpDateIndexed
import DeviceBinding.SharpDateProjection

/-! Conditional recovery from the same accepted typed packet. No probability
claim about obtaining siblings or about either exceptional outcome. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential Socket.Credential.BbsSharp
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (o : Packet)

local notation "F" => front p d n hash o.points
local notation "S" => Front.statement (front p d n hash o.points)
local notation "X" => dateFrame p d n hash o
variable (a : Proof BLSScalar) (u : HolderProof BLSScalar) (b : DateProof)
local notation "W" => read o.validity a
local notation "R" => dateResults p d n hash o b
local notation "E" => coreReturn S p.issuerBase W

/-- The returned holder and tag satisfy the original keyed credential equation.
In addition, the actual readers agree on the signed DATE value and opening,
or give a tested DATE relation or two distinct messages opening the same
original point. No issuance history is an input to this argument. -/
theorem joint_recovery (H : Address → FieldWord) (x : BLSScalar)
    (accepted : verify p d n hash H x o = true)
    (validity : (compact S).TranscriptPair S o.validity a)
    (holder : (holderCompact S).TranscriptPair S o.holder u)
    (datePair : (d.fs p.pg).TranscriptPair (F).dateView o.date b)
    (r₁ : W 1 ≠ 0) (r₃ : W 2 ≠ 0)
    (nonzero : p.pg.Y1 ≠ 0) :
    Issued p (recovered p d n hash o a u) x ∧
    holderPoint S W = (recovered p d n hash o a u).holder • p.holderBase ∧
    Opens p.pg o.points.commitment ((recovered p d n hash o a u).value, opening W) ∧
    (((∃ v, E = .inl v ∧ (X).JointWitness x o v R) ∧ Matched p d n hash o a b) ∨
      (∃ e : BLSScalar × BLSScalar, d.extract p.pg (F).dateView o.date b = .inr e ∧
        e.1 ≠ 0 ∧ e.1 • p.pg.Y0 + e.2 • p.pg.Y1 = 0) ∨
      (∃ v i j, E = .inl v ∧ (X).MessageConflict o v R i j ∧
        Opens p.pg o.points.commitment i ∧ Opens p.pg o.points.commitment j)) := by
  obtain ⟨issued,point,opens⟩ :=
    recovered_issued p d n hash o a u H x accepted validity holder r₁ r₃
  refine ⟨issued,point,opens,?_⟩
  rcases indexed_date p d n hash o a b H x accepted validity datePair r₁ r₃ with ok | alt
  · exact .inl ⟨ok,matched_of_joint p d n hash o a b x ok datePair⟩
  · exact .inr (checked_alternative p d n hash o a b x nonzero alt)

end DeviceBinding.SharpDate

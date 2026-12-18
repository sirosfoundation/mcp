-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateFrame

/-! Interpretation of the joint output and the two tested alternatives. -/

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

/-- An actual DATE output with the same value and blinder as the core. -/
def Matched : Prop :=
  d.extract p.pg (F).dateView o.date b =
    .inl ([(message W, opening W)], ((message W).val, opening W)) ∧
  d.lo ≤ (message W).val ∧ (message W).val ≤ d.hi

theorem matched_of_joint (x : BLSScalar)
    (joint : ∃ v, E = .inl v ∧ (X).JointWitness x o v R)
    (pair : (d.fs p.pg).TranscriptPair (F).dateView o.date b) :
    Matched p d n hash o a b := by
  obtain ⟨v,hv,_,_,ρ,ops,_,modules⟩ := joint
  have data := modules 0
  dsimp only at data
  rw [dateCoordinate] at data
  obtain ⟨_,_,_,w,out,_,_⟩ := data
  unfold coreReturn at hv
  obtain rfl := Sum.inl.inj hv
  change [(message W, opening W)] = [(message W, ρ 0)] at ops
  have blind := (Prod.mk.inj (List.cons.inj ops).1).2
  change d.extract p.pg (F).dateView o.date b =
    .inl ([(message W, ρ 0)],w) at out
  rw [← blind] at out
  rcases reader_cases d p.pg (F).dateView o.date b pair with
    ⟨z,h,_,lo,hi⟩ | ⟨e,h,_⟩
  · have eq := (Prod.mk.inj (Sum.inl.inj (out.symm.trans h))).1
    have same := (List.cons.inj eq).1
    subst z
    exact ⟨h,lo,hi⟩
  · rw [out] at h
    contradiction

/-- Only the actual DATE relation output or two returned different-message
openings of the original commitment can remain in the exception branch. -/
theorem checked_alternative (x : BLSScalar) (nonzero : p.pg.Y1 ≠ 0)
    (alt : (X).Alternative x o E R) :
    (∃ e : BLSScalar × BLSScalar, d.extract p.pg (F).dateView o.date b = .inr e ∧
      e.1 ≠ 0 ∧ e.1 • p.pg.Y0 + e.2 • p.pg.Y1 = 0) ∨
    (∃ v i j, E = .inl v ∧ (X).MessageConflict o v R i j ∧
      Opens p.pg o.points.commitment i ∧ Opens p.pg o.points.commitment j) := by
  rcases alt with ⟨_,bad,_⟩ | ⟨i,e,h,valid⟩ | ⟨v,i,j,h,conflict⟩
  · cases bad
  · exact .inl ⟨e,h,valid⟩
  · have clash := ((X).conflict_iff_messageConflict o v R i j
      (dateWired p d n hash o) nonzero).mp conflict
    obtain ⟨l,_,_,_,_,c,mem,oi,oj,_⟩ := conflict
    change c ∈ [o.points.commitment] at mem
    rw [List.mem_singleton] at mem
    rw [mem] at oi oj
    exact .inr ⟨v,i,j,h,clash,oi,oj⟩

end DeviceBinding.SharpDate

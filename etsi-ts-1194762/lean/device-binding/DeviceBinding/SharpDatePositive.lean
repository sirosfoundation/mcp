-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateJoint
import DeviceBinding.SharpDateNativeTest
import DeviceBinding.SharpDateCoreTest

/-! A positive regression with two explicit reply functions. We do not
condition a random oracle on the existence of either reply function. -/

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
variable (a : Proof BLSScalar) (b : DateProof)
local notation "W" => read o.validity a
local notation "R" => dateResults p d n hash o b
local notation "E" => coreReturn S p.issuerBase W

/-- Equal actual reader outputs exclude both kinds of exceptional evidence. -/
theorem matched_excludes (x : BLSScalar) (same : Matched p d n hash o a b) :
    ¬ (X).Alternative x o E R := by
  intro alt
  rcases alt with ⟨_,bad,_⟩ | ⟨i,e,h,_⟩ | ⟨v,i,j,h,conflict⟩
  · cases bad
  · have eq : (R) i = .inl ([(message W,opening W)],
        ((message W).val,opening W)) := same.1
    rw [eq] at h
    contradiction
  · obtain ⟨k,ops,z,out,mem,_,_,_,_,neq,_⟩ := conflict
    have eq : (R) k = .inl ([(message W,opening W)],
        ((message W).val,opening W)) := same.1
    have opsEq := (Prod.mk.inj (Sum.inl.inj (out.symm.trans eq))).1
    subst ops
    unfold coreReturn at h
    obtain rfl := Sum.inl.inj h
    have pos : d.position = 0 := Subsingleton.elim _ _
    simp [dateFrame,DateRangePortConfig.wire,pos] at mem
    exact neq (mem.1.trans mem.2.symm)

def Successful (x : BLSScalar) (w : Credential) (rho : BLSScalar) (q : Packet) : Prop :=
  verify p d n hash (fun _ => 1) x o = true ∧
  verify p d n hash (fun _ => 0) x q = true ∧ o.points = q.points ∧
  (compact S).TranscriptPair S o.validity q.validity ∧
  (holderCompact S).TranscriptPair S o.holder q.holder ∧
  (d.fs p.pg).TranscriptPair (F).dateView o.date q.date ∧
  recovered p d n hash o q.validity q.holder = w ∧
  opening (read o.validity q.validity) = rho ∧
  Matched p d n hash o q.validity q.date ∧
  ∃ v, coreReturn S p.issuerBase (read o.validity q.validity) = .inl v ∧
    (X).JointWitness x o v (dateResults p d n hash o q.date)

section Honest

variable (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (t : Coins) (rho : BLSScalar) (tape : Tape d)
local notation "O" => wallet p d n hash (fun _ => 1) cyclic w t rho tape
local notation "Q" => wallet p d n hash (fun _ => 0) cyclic w t rho tape
local notation "V" => Front.dateView (front p d n hash (walletPoints p n w t rho))

/-- The two wallet calls actually return the same credential, DATE value
and opening through the readers. There is no binding assumption here. -/
theorem honest_join (x : BLSScalar) (ok : Eligible p d w t rho x) :
    Successful p d n hash O x w rho Q := by
  have yes := complete p d n hash (fun _ => 1) cyclic w t rho tape x ok
  have other := complete p d n hash (fun _ => 0) cyclic w t rho tape x ok
  obtain ⟨pair,holder,ex,h⟩ := test_core p d n hash cyclic w t rho tape x ok
  obtain ⟨datePair,exactDate⟩ := honest_reader d p.pg V cyclic (w.value,rho) tape 1 0
    (by decide) rfl ok.lower ok.upper
  have msg : message (read (O).validity (Q).validity) = w.value := by
    rw [ex]
    exact neg_neg w.value
  have op : opening (read (O).validity (Q).validity) = rho := by
    rw [ex]
    exact neg_neg rho
  have matched : Matched p d n hash O (Q).validity (Q).date := by
    unfold Matched
    rw [msg,op]
    exact ⟨exactDate,ok.lower,ok.upper⟩
  refine ⟨yes,other,rfl,pair,holder,datePair,?_,op,matched,?_⟩
  · unfold recovered
    rw [msg,h,ex]
    have tag : recoveredCredential (prepare p w t n rho) (secrets w t rho) = w.tag := by
      change ((t.r₂ : BLSScalar)⁻¹ / (t.r₁ : BLSScalar)) •
        (((t.r₁ : BLSScalar) * (t.r₂ : BLSScalar)) • w.tag) = _
      rw [← mul_smul, ← mul_assoc, div_mul_cancel₀ _ t.r₁.ne_zero,
        inv_mul_cancel₀ t.r₂.ne_zero, one_smul]
    have exp : issuerExponent (secrets w t rho) = w.exponent := neg_neg w.exponent
    have shift : secrets w t rho 4 = t.shift := rfl
    change Credential.mk (recoveredCredential (prepare p w t n rho) (secrets w t rho))
      (issuerExponent (secrets w t rho)) _ w.value = w
    rw [tag,exp,shift,add_sub_cancel_right]
  · have r₁ : read (O).validity (Q).validity 1 ≠ 0 := by
      rw [ex]
      exact t.r₁.ne_zero
    have r₃ : read (O).validity (Q).validity 2 ≠ 0 := by
      rw [ex]
      exact inv_ne_zero t.r₂.ne_zero
    exact (indexed_date p d n hash O (Q).validity (Q).date (fun _ => 1)
      x yes pair datePair r₁ r₃).resolve_right
      (matched_excludes p d n hash O (Q).validity (Q).date x matched)

end Honest

theorem Fixture.successful_join (b : Fixture.Basis) (tape : Tape Fixture.request) :
    let run := fun (c : FieldWord) =>
      wallet (Fixture.sharp b) Fixture.request Fixture.nonce hash (fun _ => c)
        b.cyclic (Fixture.tag b) Fixture.draws 1 tape
    Successful (Fixture.sharp b) Fixture.request Fixture.nonce hash (run 1)
      1 (Fixture.tag b) 1 (run 0) :=
  honest_join _ _ _ _ b.cyclic _ _ _ tape 1 (Fixture.ready b)

end DeviceBinding.SharpDate

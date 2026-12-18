-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecOverlapWitness
import DeviceBinding.SharpVecReplayPositive

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Online Online.Common OracleComp OracleSpec Overlap
variable (b : SharpDate.Fixture.Basis)
    (hash : Digest 5 2 2) (nonce : Config 5 2 2 → ProbComp PluginNonce)
    (side : Bool)
local notation "R" => registration b
local notation "I" => holder b false
local notation "J" => holder b true
local notation "Empty" => (fun _ : Address 5 2 2 => (none : Option FieldWord))

def narrower : DateRangePortConfig 2 :=
  ⟨date.context,1,1,2,by decide,by decide⟩

theorem different_ranges : date.position = narrower.position ∧ date.lo < narrower.lo ∧
    narrower.hi < date.hi ∧ layout.pos narrower.position = 3 := by decide

/-- A second local range reader on the same row, selected slot, value
and blinding. The extra pair is constructed separately after recovery. -/
def BothRanges (p : Config 5 2 2) (x : BLSScalar) (n : PluginNonce)
    (u : Replay.Saved 5 2 2) (rho : Fin 2 → BLSScalar) : Prop :=
  ∃ (s : Siblings 5 2) (a c : SharpDate.DateProof),
    let o := u.1.1
    let rr := readings p n hash narrower o s a c
    let frontView := (front p n hash o.points o.disclosed).dateView
    u.2 = some s ∧ Native p n hash o s ∧
    (narrower.fs p.bases.pg).TranscriptPair frontView a c ∧
    (∃ v, core p n hash o s = .inl v ∧
      (both p n hash narrower).JointWitness x o v rr) ∧
    ∀ i, rr i = exactResult (raw side 3) (rho 1)

variable [DecidableEq (Address 5 2 2)]
local notation "T" => seen R hash (fun _ => I) (fun _ => J) nonce (fun _ => Empty) side

omit [DecidableEq (Address 5 2 2)] in
theorem chosen_vector (k : BLSScalarˣ) (a c : Entry 5 BLSScalar) (e f : BLSScalar)
    (ha : issue ((R).parameters k) k policy (I).raw (I).point e = some a)
    (hc : issue ((R).parameters k) k policy (J).raw (J).point f = some c) :
    (chosen I J a c side).value = raw side := by
  have ea := (exact_entry _ _ _ _ _ _ ha).2.2.2.2.2.2.2.1
  have ec := (exact_entry _ _ _ _ _ _ hc).2.2.2.2.2.2.2.1
  cases side
  · exact ea
  · exact ec

theorem overlap_test (t : SharpDate.Tape narrower) :
    ∃ (z : View 5 2 2 BLSScalar × ℕ × Bool) (k : BLSScalarˣ)
      (n : PluginNonce) (u : Replay.Saved 5 2 2) (rho : Fin 2 → BLSScalar),
      let p := (R).parameters k
      z ∈ support (T) ∧ z.2 = (4,true) ∧
      (∃ v, z.1.2 = some (n,v) ∧ retain p n hash v.1.2 = some u.1) ∧
      Keyed.Framed p n hash k policy z.1.1.log u ∧ BothRanges hash side p k n u rho := by
  obtain ⟨z,hz,_,_,bit,k,_,y,_,eq,attributed⟩ := (positive_replay b hash nonce side).2
  subst z
  obtain ⟨e,f,a,c,n,r,v,u,ha,hc,_,_,_,_,_,shown,_,_,_,_,ret,ok,_,_,hit,frame⟩ := attributed
  refine ⟨_,k,n,u,r.rho,hz,bit,⟨v,shown,ret⟩,frame,?_⟩
  let p := (R).parameters k
  let w := chosen I J a c side
  obtain ⟨s,hs,native,got,valid,_⟩ := hit
  have report : Keyed.report p n hash u.1.1 s = .credential w r.rho := by
    unfold Keyed.submit at got
    rw [hs] at got
    exact Option.some.inj got
  have value : selected p w.value = raw side 3 :=
    congrFun (chosen_vector b side k a c e f ha hc) 3
  have lo : narrower.lo ≤ (selected p w.value).val := by
    rw [value]; cases side <;> decide
  have hi : (selected p w.value).val ≤ narrower.hi := by
    rw [value]; cases side <;> decide
  obtain ⟨pair,ec,joint,reads⟩ := extra p n hash narrower u.1.1 s k u.1.2 w r.rho
    ok native report valid rfl (R).cyclic lo hi t 1 2 (by decide)
  refine ⟨s,_,_,hs,native,pair,⟨_,ec,joint⟩,fun i => ?_⟩
  rw [← value]
  exact reads i

end DeviceBinding.SharpVec.Honest.Example

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecLog

namespace DeviceBinding.SharpVec.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest
variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
variable {Raw : Type} (o : Packet L N D) (s : Siblings L N)
local notation "X" => frame p n hash
local notation "F" => front p n hash o.points o.disclosed
local notation "V" => vector (Front.statement F) o.validity s.validity o.holder s.holder
local notation "W" => read o.validity s.validity
local notation "E" => core p n hash o s
local notation "R" => plugin p n hash o s

theorem reported_core (w : Honest.Credential L) (rho : Fin N → BLSScalar)
    (got : report p n hash o s = .credential w rho) : E = .inl V := by
  unfold report at got
  cases eq : E with
  | inr e => rw [eq] at got; contradiction
  | inl v =>
    unfold core reader at eq
    split at eq
    · contradiction
    · split at eq
      · contradiction
      · exact eq.symm

variable (x : BLSScalar)

theorem reported_alignment (w : Honest.Credential L) (rho : Fin N → BLSScalar)
    (valid : Valid p n hash o s x w rho) (hp : (X).PluginsHold o R) :
    (X).Aligned o V R := by
  have act := valid.actual
  have blind := valid.blinding
  subst w
  subst rho
  intro i
  let j := p.date.position
  let y := (V).values (p.layout.pos j)
  let a := W.2.2.2.2.2 j
  have hit : R i = .inl ([(y,a)],(y.val,a)) := valid.date
  have localH := hp i
  rw [hit] at localH
  refine ⟨_,_,hit,?_,?_,localH⟩
  · simp [frame, DateRangePortConfig.wire, vector, List.getD, List.getElem?_ofFn,
        p.date.position.isLt, y,a,j]
    rfl
  · simp [frame, DateRangePortConfig.wire, List.getElem?_ofFn, p.date.position.isLt,y,j]

private theorem explain (v : Credential.Vector BLSScalar L (scheme p).Auth)
    (result : E = .inl v) (hc : (X).CoreHolds x o E)
    (align : (X).Aligned o v R) (joint : (X).JointWitness x o v R)
    (M : Fin L → BLSScalar) (values : v.values = (X).enc ∘ M) :
    (X).Explains x o E R M := by
  have all : ∀ i, ∃ ops y, R i = .inl (ops,y) ∧
      ops.map (fun x => some x.1) = ((X).wire i o).map
        (fun b => (((X).indices o)[b]?).map ((X).enc ∘ M)) ∧
      List.Forall₂ (Opens (X).pg) (((X).meaning i).commits ((X).statement i o)) ops ∧
      ((X).meaning i).rel ((X).statement i o) ops y := by
    intro i
    obtain ⟨ops,y,out,_,vals,op,rel⟩ := align i
    rw [values] at vals
    refine ⟨ops,y,out,vals,op,rel ?_⟩
    have ve := congrArg (List.filterMap id) vals
    simp only [List.filterMap_map,Function.id_comp] at ve
    rw [← List.filterMap_eq_map]
    exact (congrArg (((X).meaning i).iss ((X).statement i o)) ve).mpr
      (linked p n hash o M i)
  refine ⟨True.intro,⟨?_,?_⟩,v,result,hc,values,joint.1,align,?_⟩
  · intro j hj
    have H := joint.2.1 j hj
    rw [values] at H
    exact H
  · intro i
    obtain ⟨ops,y,_,vals,op,rel⟩ := all i
    exact ⟨ops,y,vals,op,rel⟩
  · intro i
    obtain ⟨ops,y,out,_,_,rel⟩ := all i
    exact ⟨ops,y,out,rel⟩

variable (policy : Policy L Raw) (log : List (Entry L Raw))

/-- In both conclusions the core and plugin results are computed by the
actual readers on the same saved packet and siblings. -/
def Framed (r : Replay.Saved L N D) : Prop :=
  ∃ s w rho a v, r.2 = some s ∧ Native p n hash r.1.1 s ∧
    submit p n hash r = some (.credential w rho) ∧
    Valid p n hash r.1.1 s x w rho ∧ Record p x policy log w a ∧
    core p n hash r.1.1 s = .inl v ∧
    (X).JointWitness x r.1.1 v (plugin p n hash r.1.1 s) ∧
    (X).Explains x r.1.1 (core p n hash r.1.1 s)
      (plugin p n hash r.1.1 s) a.input.2

theorem delivered_frame (r : Replay.Saved L N D) (accepted : Replay.Accepted p n hash x r.1)
    (delivery : Delivered p n hash x policy log r) : Framed p n hash x policy log r := by
  obtain ⟨s,w,rho,a,h,native,got,valid,row⟩ := delivery
  have reported := got
  unfold submit at reported
  rw [h] at reported
  have result := reported_core p n hash r.1.1 s w rho (Option.some.inj reported)
  obtain ⟨bound,hc,hp⟩ := installation p n hash r.1.1 s (Replay.oracle r.1) x accepted native
  have align := reported_alignment p n hash r.1.1 s x w rho valid hp
  let v := vector (front p n hash r.1.1.points r.1.1.disclosed).statement
    r.1.1.validity s.validity r.1.1.holder s.holder
  have hv : (X).CoreHolds x r.1.1 (.inl v) := by
    rw [← show core p n hash r.1.1 s = .inl v from result]
    exact hc
  have uniq : ((X).indices r.1.1).Nodup := p.layout.unique
  have joint := (X).joint_of_aligned x r.1.1 v (plugin p n hash r.1.1 s) bound (wired p n hash r.1.1)
    uniq hv align (domains p n hash r.1.1 v.values)
  have values : v.values = (X).enc ∘ a.input.2 := by
    rw [row.key,valid.actual]
    rfl
  exact ⟨s,w,rho,a,v,h,native,got,valid,row,result,joint,
    explain p n hash r.1.1 s x v result hc align joint _ values⟩

theorem framed_iff (r : Replay.Saved L N D) (accepted : Replay.Accepted p n hash x r.1) :
    Framed p n hash x policy log r ↔ Delivered p n hash x policy log r := by
  refine ⟨?_, delivered_frame p n hash x policy log r accepted⟩
  rintro ⟨s,w,rho,a,_,h,native,got,valid,row,_⟩
  exact ⟨s,w,rho,a,h,native,got,valid,row⟩

end DeviceBinding.SharpVec.Keyed

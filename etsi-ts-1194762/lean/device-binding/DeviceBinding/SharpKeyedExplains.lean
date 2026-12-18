-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpKeyedLog

/-! A delivered credential on an accepted original supplies the common
frame witness. The frame uses the encoded value of the very same signed
row. The separate Record check retains the raw input and holder point. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest

variable {Raw : Type} (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (o : Packet) (s : Replay.Siblings)
local notation "X" => frame p d n hash
local notation "F" => front p d n hash o.points
local notation "V" => vector (Front.statement F) o.validity s.validity o.holder s.holder
local notation "W" => read o.validity s.validity
local notation "E" => core p d n hash o s
local notation "R" => plugin p d n hash o s

theorem reported_core (w : Credential) (rho : BLSScalar)
    (got : report p d n hash o s = .credential w rho) : E = .inl V := by
  have ok : ∀ e, E ≠ .inr e := by
    intro e eq
    unfold report at got
    rw [eq] at got
    contradiction
  by_cases a : W 1 = 0
  · apply False.elim
    apply ok (.inl (W 0))
    unfold core reader
    rw [ite_eq_left a]
    rfl
  by_cases b : W 2 = 0
  · apply False.elim
    apply ok (.inr ((V).witness.holder,(V).values 0))
    unfold core reader
    rw [ite_eq_right a,ite_eq_left b]
    rfl
  unfold core reader
  rw [ite_eq_right a,ite_eq_right b]
  rfl

variable (x : BLSScalar)

theorem reported_alignment (w : Credential) (rho : BLSScalar)
    (valid : Valid p d n hash o s x w rho) (hp : (X).PluginsHold o R) :
    (X).Aligned o V R := by
  have act := valid.actual
  have blind := valid.blinding
  subst w
  subst rho
  intro i
  have hit : R i = .inl ((V).ops,(((V).values 0).val,opening W)) := valid.date
  have localH := hp i
  rw [hit] at localH
  have pos : d.position = 0 := Subsingleton.elim _ _
  have slot : (X).wire i o = [0] := by
    change [d.position.val] = [0]
    rw [pos]
    rfl
  refine ⟨_,_,hit,?_,?_,localH⟩
  · rw [slot]
    rfl
  · rw [slot]
    rfl

private theorem explain (v : Vector BLSScalar 1 (scheme p).Auth)
    (result : E = .inl v) (hc : (X).CoreHolds x o E)
    (align : (X).Aligned o v R) (joint : (X).JointWitness x o v R)
    (M : Fin 1 → BLSScalar) (values : v.values = (X).enc ∘ M) :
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
      (linked p d n hash o M i)
  refine ⟨True.intro,⟨by simp [frame],?_⟩,v,result,hc,values,joint.1,align,?_⟩
  · intro i
    obtain ⟨ops,y,_,vals,op,rel⟩ := all i
    exact ⟨ops,y,vals,op,rel⟩
  · intro i
    obtain ⟨ops,y,out,_,_,rel⟩ := all i
    exact ⟨ops,y,out,rel⟩

variable (policy : Policy Raw) (log : Online.Log Raw)

/-- In both conclusions the core and plugin results are computed by the
actual readers on the same saved packet and siblings. -/
def Framed (r : Replay.Saved) : Prop :=
  ∃ s w rho a v, r.2 = some s ∧ Replay.Native p d n hash r.1.1 s ∧
    submit p d n hash r = some (.credential w rho) ∧
    Valid p d n hash r.1.1 s x w rho ∧ Record p x policy log w a ∧
    core p d n hash r.1.1 s = .inl v ∧
    (X).JointWitness x r.1.1 v (plugin p d n hash r.1.1 s) ∧
    (X).Explains x r.1.1 (core p d n hash r.1.1 s)
      (plugin p d n hash r.1.1 s) (fun _ => a.input.2)

theorem delivered_frame (r : Replay.Saved) (accepted : Replay.Accepted p d n hash x r.1)
    (delivery : Delivered p d n hash x policy log r) : Framed p d n hash x policy log r := by
  obtain ⟨s,w,rho,a,h,native,got,valid,row⟩ := delivery
  have reported := got
  unfold submit at reported
  rw [h] at reported
  have result := reported_core p d n hash r.1.1 s w rho (Option.some.inj reported)
  obtain ⟨bound,hc,hp⟩ := installation p d n hash s x r.1 accepted native
  have align := reported_alignment p d n hash r.1.1 s x w rho valid hp
  let v := vector (front p d n hash r.1.1.points).statement
    r.1.1.validity s.validity r.1.1.holder s.holder
  have hv : (X).CoreHolds x r.1.1 (.inl v) := by
    rw [← show core p d n hash r.1.1 s = .inl v from result]
    exact hc
  have uniq : ((X).indices r.1.1).Nodup := by
    change ([0] : List (Fin 1)).Nodup
    simp
  have joint := (X).joint_of_aligned x r.1.1 v (plugin p d n hash r.1.1 s) bound (wired p d n hash r.1.1)
    uniq hv align (dateDomain p d n hash r.1.1 v.values)
  have values : v.values = (X).enc ∘ (fun _ : Fin 1 => a.input.2) := by
    rw [row.key,valid.actual]
    rfl
  exact ⟨s,w,rho,a,v,h,native,got,valid,row,result,joint,
    explain p d n hash r.1.1 s x v result hc align joint _ values⟩

theorem framed_iff (r : Replay.Saved) (accepted : Replay.Accepted p d n hash x r.1) :
    Framed p d n hash x policy log r ↔ Delivered p d n hash x policy log r := by
  refine ⟨?_, delivered_frame p d n hash x policy log r accepted⟩
  rintro ⟨s,w,rho,a,_,h,native,got,valid,row,_⟩
  exact ⟨s,w,rho,a,h,native,got,valid,row⟩

end DeviceBinding.SharpDate.Keyed

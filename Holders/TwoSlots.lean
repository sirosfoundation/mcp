-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Holders.Atomic
import Holders.TwoRecords

/-! A supported two-slot disclosure for the overlapping six-field installation.
We exhibit the registration, two independent supported signatures, and
the atomic action on the resulting live roster. No law is conditioned on
these successful choices. -/
namespace DeviceBinding.DateComparison.Six.Sharp.Group
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
open Socket.Credential.MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable (p : Parameters) (u : BLSScalarˣ)
local notation "C" => install p u
local notation "F" => DatePm.Example.pmPort p

variable [DecidableEq (SharpVec.Address 6 2 1)]
abbrev Message := Mixed.Group.Reply 6 2 1 2 2
abbrev Events := List Message
def own : Fin 2 → Fin 1 := fun _ => 0
def hear (s : Events) (r : Message) := r :: s
def installed (x : BLSScalarˣ) : Mixed.Group.Accounts 2 1 :=
  ⟨fun _ => some x,fun _ => true,fun _ => none,2⟩

def readyState (a : Events) (x : BLSScalarˣ) (o : Fin 2 → Item 6 BLSScalar) :
    Port.State (channel C F policy) 2 (Mixed.Group.Memory 2 1 Events) :=
  ⟨fun i => some (o i),fun _ => none,⟨a,installed x,.idle⟩,fun _ => none,[],⟨0,2,0,0⟩⟩

theorem twoSlots (a : Events) (x : BLSScalarˣ) (o : Fin 2 → Item 6 BLSScalar)
    (r : Fin 2 → Signature) (j : Diary 2 6 BLSScalar)
    (ok : ∀ i, allowed C F policy (o i)) :
    let rs : Mixed.Group.Bundle 2 := [(0,r 0),(1,r 1)]
    let z := readyState p u a x o
    let commands := Mixed.Group.packet C F policy own (Mixed.Group.askOpen hear 0)
    Tree.play (Mixed.sign C u policy) (actual C (withFamily p) F p.cyclic u policy) Tree.snapshot
      (Port.compile commands z) (fun i => some (r i)) j =
    pure ((⟨.opened x.val rs :: a, Mixed.Group.settle (installed x) 0 rs,.idle⟩,z.table,z.trail),
      .release 1 (o 1) (r 1) :: .release 0 (o 0) (r 0) :: j) := by
  have E := Mixed.Group.atomic C F policy hear (Mixed.sign C u policy)
    (actual C (withFamily p) F p.cyclic u policy) Tree.snapshot own (readyState p u a x o)
    0 x (fun i => some (r i)) j o r rfl rfl rfl (Mixed.Group.once own (installed x) 0).2
    (fun i _ => ⟨rfl,ok i,rfl⟩)
  exact E

theorem both_registered :
    ∃ (m w : Record) (v : BLSScalarˣ) (r s : Signature), m 1 ≠ w 1 ∧
      let fresh : Mixed.Group.Memory 2 1 Events := Mixed.Group.initial [] 2
      let pk := v.val • (C).bases.holderBase
      let b := Mixed.Group.insertKey fresh.accounts 0 v
      let state : Mixed.Group.Memory 2 1 Events := ⟨[.point pk],b,.idle⟩
      (.skip,⟨[],b,.publish pk⟩) ∈ support (Mixed.Group.prepare C F policy own fresh (.register 0)) ∧
      Mixed.Group.prepare C F policy own state (.reserve 0 m) =
        pure (.reserve 0 (item p v m),{state with job := .enrolling 0}) ∧
      Mixed.Group.prepare C F policy own state (.reserve 1 w) =
        pure (.reserve 1 (item p v w),{state with job := .enrolling 1}) ∧
      allowed C F policy (item p v m) ∧ allowed C F policy (item p v w) ∧
      some r ∈ support (Mixed.sign C u policy (item p v m)) ∧
      some s ∈ support (Mixed.sign C u policy (item p v w)) := by
  obtain ⟨m,w,v,r,s,ne,_,_,a,b,R,S⟩ := twoFeasible p u
  refine ⟨m,w,v,r,s,ne,?_,?_,?_,a,b,R,S⟩
  · exact (Mixed.Group.registration C F policy own (Mixed.Group.initial [] 2) 0 v hear rfl).1
  · exact Mixed.Group.same_key C F policy own _ 0 v 0 m rfl rfl (by simp [Mixed.Group.insertKey])
  · exact Mixed.Group.same_key C F policy own _ 0 v 1 w rfl rfl (by simp [Mixed.Group.insertKey])

end DeviceBinding.DateComparison.Six.Sharp.Group

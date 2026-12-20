-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.BbsSharpReader
import Socket.Credential.HolderFrame
import DeviceBinding.SharpDateJoint
import DeviceBinding.SharpReplayNative

/-! A keyed credential and unchanged DATE. Scope the installation to one
issuer, one set of bases and one domain. Each original fixes the front used
by all three readers. No holder or date witness is an input to extraction. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)

def profile : Bases BlsG1 :=
  ⟨p.issuerBase,p.holderBase,p.constantPoint,p.attributeBase⟩

abbrev scheme := (profile p).scheme (F := BLSScalar)

def frame : Frame (scheme p) BlsG1 BLSScalar Packet 1 where
  pg := p.pg
  enc := id
  admits _ := True
  pkOf _ := p.issuer
  context _ := ()
  commitments z := [z.points.commitment]
  indices _ := [0]
  disclosed _ := []
  Statement _ := DateRangePortStatement
  statement _ z := (front p d n hash z.points).dateView
  meaning _ := d.meaning p.pg
  wire _ _ := d.wire

variable (o : Packet) (s : Replay.Siblings)
local notation "X" => frame p d n hash
local notation "S" => Front.statement (front p d n hash (Packet.points o))

def core : (scheme p).Result :=
  reader S p.issuerBase o.validity s.validity o.holder s.holder

def plugin : (X).Results :=
  fun _ => d.extract p.pg (front p d n hash o.points).dateView o.date s.date

theorem wired : (X).Wired o :=
  dateWired p d n hash o

theorem linked (m : Fin 1 → BLSScalar) : (X).Linked m o := by
  intro i
  have pos : d.position = 0 := Subsingleton.elim _ _
  simp [frame,DateRangePortConfig.wire,pos]
  rfl

variable (x : BLSScalar) (z : Replay.Decor)
local notation "E" => core p d n hash (Prod.fst z) s
local notation "R" => plugin p d n hash (Prod.fst z) s

/-- Only the retained original is checked with the issuer secret.
The two readers see just their actual sibling proofs and the original. -/
theorem installation (ok : Replay.Accepted p d n hash x z)
    (pairs : Replay.Native p d n hash z.1 s) :
    (X).BoundTo x z.1 ∧ (X).CoreHolds x z.1 E ∧ (X).PluginsHold z.1 R := by
  obtain ⟨key,gate,_⟩ := accepted_key p d n hash z.1 (Replay.oracle z) x ok
  have h := reader_sound (front p d n hash z.1.points).statement p.issuerBase
    z.1.validity s.validity z.1.holder s.holder (X) z.1 rfl rfl rfl rfl
    x key rfl pairs.validity pairs.holder gate
  exact ⟨h.1,h.2,dateHolds p d n hash z.1 s.date pairs.datePair⟩

/-- Complete ordered opening agreement or an actual alternative from
the common composition contract, including the two new core tests. -/
theorem joined (ok : Replay.Accepted p d n hash x z)
    (pairs : Replay.Native p d n hash z.1 s) :
    (∃ v, E = .inl v ∧ (X).JointWitness x z.1 v R) ∨ (X).Alternative x z.1 E R := by
  obtain ⟨bound,hc,hp⟩ := installation p d n hash s x z ok pairs
  apply (X).indexedConditional x z.1 E R bound (wired p d n hash z.1) _ hc hp
  · exact fun v _ _ => dateDomain p d n hash z.1 v.values
  · change ([0] : List (Fin 1)).Nodup
    simp

end DeviceBinding.SharpDate.Keyed

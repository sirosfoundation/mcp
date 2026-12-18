-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecProtocol
import Socket.Credential.SharpVecReader
import Socket.Credential.SharpVecAttribution

namespace DeviceBinding.SharpVec
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-! The DATE verifier and extractor receive the public commitment in
the configured slot. The core reader is independent of every predicate.
The frame uses encoded scalars and a single installed key and domain. -/

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)

abbrev scheme := p.bases.scheme (F := BLSScalar)

def frame : Credential.Frame (scheme p) BlsG1 BLSScalar (Packet L N D) 1 where
  pg := p.bases.pg
  enc := id
  admits _ := True
  pkOf _ := p.issuer
  context _ := ()
  commitments o := List.ofFn o.points.commitments
  indices _ := List.ofFn p.layout.pos
  disclosed o := List.ofFn fun i => (p.layout.rev i,o.disclosed i)
  Statement _ := DateRangePortStatement
  statement _ o := (front p n hash o.points o.disclosed).dateView
  meaning _ := p.date.meaning p.bases.pg
  wire _ _ := p.date.wire

variable (o : Packet L N D) (s : Siblings L N)
local notation "X" => frame p n hash
local notation "F" => front p n hash o.points o.disclosed

def core : (scheme p).Result :=
  reader (F).statement o.validity s.validity o.holder s.holder

def plugin : (X).Results :=
  fun _ => p.date.extract p.bases.pg (F).dateView o.date s.date

theorem wired : (X).Wired o :=
  fun _ => p.date.wired p.bases.pg (F).dateView o.points.commitments rfl

theorem selected : (X).selectedCoordinates o 0 = [p.layout.pos p.date.position] := by
  simp [Credential.Frame.selectedCoordinates, frame, DateRangePortConfig.wire,
    List.getElem?_ofFn, p.date.position.isLt]

theorem domains (m : Fin L → BLSScalar) : (X).Domains o m := by
  intro i
  have e : i = 0 := Subsingleton.elim _ _
  subst i
  rw [selected]
  rfl

theorem linked (m : Fin L → BLSScalar) : (X).Linked m o := by
  intro i
  change ([p.date.position.val].filterMap fun b =>
    ((List.ofFn p.layout.pos)[b]?).map fun j => m j).length = 1
  simp [List.getElem?_ofFn, p.date.position.isLt]

variable (H : Address L N D → FieldWord) (x : BLSScalar)
local notation "E" => core p n hash o s
local notation "R" => plugin p n hash o s

theorem installation (ok : verify p n hash H x o = true)
    (pairs : Native p n hash o s) :
    (X).BoundTo x o ∧ (X).CoreHolds x o E ∧ (X).PluginsHold o R := by
  obtain ⟨key,gate⟩ := accepted_key p n hash o H x ok
  have h := reader_sound (F).statement o.validity s.validity o.holder s.holder (X) o
    rfl rfl rfl (by rw [show (X).disclosed o =
        List.ofFn (fun i => (p.layout.rev i,o.disclosed i)) from rfl, List.map_ofFn]; rfl)
    x key rfl pairs.validity pairs.holder gate
  exact ⟨h.1,h.2, fun _ => p.date.sound p.bases.pg pairs.datePair⟩

theorem joined (ok : verify p n hash H x o = true) (pairs : Native p n hash o s) :
    (∃ v, E = .inl v ∧ (X).JointWitness x o v R) ∨ (X).Alternative x o E R := by
  obtain ⟨bound,hc,hp⟩ := installation p n hash o s H x ok pairs
  exact (X).indexedConditional x o E R bound (wired p n hash o) p.layout.unique hc hp
    (fun v _ _ => domains p n hash o v.values)

end DeviceBinding.SharpVec

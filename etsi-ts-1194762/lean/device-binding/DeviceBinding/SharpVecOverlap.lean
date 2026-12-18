-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecPositionChecks

namespace DeviceBinding.SharpVec.Overlap
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 520000
set_option Elab.async false
set_option maxRecDepth 8192

open Socket.Credential
variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (other : DateRangePortConfig N) (o : Packet L N D) (s : Siblings L N)
    (a b : SharpDate.DateProof)
local notation "F" => front p n hash o.points o.disclosed
local notation "E" => core p n hash o s
local notation "V" => vector (Front.statement F) o.validity s.validity o.holder s.holder
local notation "J" => p.layout.pos p.date.position

/-- Two DATE readers on one commitment. Each uses its own interval,
proof, and sibling. This is a deterministic application of the frame,
without an additional random-oracle game. -/
def both : Frame (scheme p) BlsG1 BLSScalar (Packet L N D) 2 where
  pg := p.bases.pg
  enc := id
  admits _ := True
  pkOf _ := p.issuer
  context _ := ()
  commitments y := List.ofFn y.points.commitments
  indices _ := List.ofFn p.layout.pos
  disclosed y := List.ofFn fun i => (p.layout.rev i,y.disclosed i)
  Statement _ := DateRangePortStatement
  statement _ y := (front p n hash y.points y.disclosed).dateView
  meaning i := (![p.date,other] i).meaning p.bases.pg
  wire i _ := (![p.date,other] i).wire

local notation "X" => both p n hash other

def readings : (X).Results :=
  fun i => (![p.date,other] i).extract p.bases.pg (F).dateView
    (![o.date,a] i) (![s.date,b] i)

local notation "R" => readings p n hash other o s a b

theorem two {α β : Type} (rel : α → β → β → Prop) (q t : α) (l r u v : β)
    (h : rel q l r) (g : rel t u v) (i : Fin 2) :
    rel (![q,t] i) (![l,u] i) (![r,v] i) := by
  fin_cases i
  · exact h
  · exact g

variable (same : other.position = p.date.position)
include same

theorem same_wire (i : Fin 2) : (X).wire i o = [p.date.position.val] := by
  fin_cases i
  · rfl
  · exact congrArg (fun j : Fin N => [j.val]) same

theorem positions (i : Fin 2) : (X).selectedCoordinates o i = [J] := by
  rw [Frame.selectedCoordinates,same_wire p n hash other o same]
  simp [both,List.getElem?_ofFn,p.date.position.isLt]

theorem connected : (X).Wired o := by
  intro i
  fin_cases i
  · exact p.date.wired p.bases.pg (F).dateView o.points.commitments rfl
  · exact other.wired p.bases.pg (F).dateView o.points.commitments
      (congrArg o.points.commitments same.symm)

theorem domains (m : Fin L → BLSScalar) : (X).Domains o m := by
  intro i
  rw [positions p n hash other o same]
  rfl

variable (x : BLSScalar) (words : Replay.Words)
    (ok : Replay.Accepted p n hash x (o,words))
    (pairs : Native p n hash o s)
    (pair : (other.fs p.bases.pg).TranscriptPair
      (front p n hash o.points o.disclosed).dateView a b)
include ok pairs pair

theorem component_holds : (X).Wired o ∧ (X).BoundTo x o ∧ (X).CoreHolds x o E ∧ (X).PluginsHold o R := by
  obtain ⟨key,gate⟩ := accepted_key p n hash o (Replay.oracle (o,words)) x ok
  have hc := reader_sound (F).statement o.validity s.validity o.holder s.holder (X) o
    rfl rfl rfl (by rw [show (X).disclosed o =
        List.ofFn (fun i => (p.layout.rev i,o.disclosed i)) from rfl, List.map_ofFn]; rfl)
    x key rfl pairs.validity pairs.holder gate
  refine ⟨connected p n hash other o same,hc.1,hc.2,fun i => ?_⟩
  have localH := (![p.date,other] i).sound p.bases.pg
    (s := (F).dateView) (p := ![o.date,a] i) (q := ![s.date,b] i)
  exact localH (two (fun (d : DateRangePortConfig N) y z =>
    (d.fs p.bases.pg).TranscriptPair (F).dateView y z)
    p.date other o.date s.date a b pairs.datePair pair i)

theorem conditional :
    (∃ v, E = .inl v ∧ (X).JointWitness x o v R) ∨ (X).Alternative x o E R := by
  obtain ⟨wire,bound,hc,hp⟩ := component_holds p n hash other o s a b same x words ok pairs pair
  exact (X).indexedConditional x o E R bound wire
    p.layout.unique hc hp (fun v _ _ => domains p n hash other o same v.values)

end DeviceBinding.SharpVec.Overlap

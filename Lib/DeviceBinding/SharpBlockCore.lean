-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBlockReplay
import Socket.Credential.FamilyBlocks

/-! Keyed credential gate, independent of the number and nature of predicates. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)

open Socket.Credential.Blocks
variable {P : ℕ} {O : Type} (X : Credential.Frame (scheme p) BlsG1 BLSScalar O P)
    (project : O → Packet L N D)

structure Alignment : Prop where
  gens : X.pg = p.bases.pg
  points : ∀ o, X.commitments o = List.ofFn (project o).points.commitments
  layout : ∀ o, X.indices o = List.ofFn p.layout.pos
  reveals : ∀ o, (X.disclosed o).map (fun i => (i.1,X.enc i.2)) =
    disclosures (front p n hash (project o).points (project o).disclosed).statement
  issuer : ∀ o, X.pkOf o = p.issuer

def block (matchFrame : Alignment p n hash X project) :
    Core X (CredentialEvidence L N) where
  read o := credentialRead p n hash (project o)
  accepts x o := keyedCheck p x (project o).points = true
  evidence o := credentialPair p n hash (project o)
  sound := by
    intro x o c check pairs
    have gate := of_decide_eq_true check
    let a := project o
    exact reader_sound (front p n hash a.points a.disclosed).statement
      a.validity c.2 a.holder c.1 X o matchFrame.gens (matchFrame.points o)
      (matchFrame.layout o) (matchFrame.reveals o) x gate.2.2.1 (matchFrame.issuer o)
      pairs.2 pairs.1 gate.2.2.2

def single : Core (frame p n hash) (CredentialEvidence L N) :=
  block p n hash (frame p n hash) id
    ⟨rfl,fun _ => rfl,fun _ => rfl,by
      intro o
      change (List.ofFn (fun i => (p.layout.rev i,o.disclosed i))).map _ = _
      rw [List.map_ofFn]
      rfl,fun _ => rfl⟩

def oneDate : Family (frame p n hash) SharpDate.DateProof where
  read o t _ := p.date.extract p.bases.pg (front p n hash o.points o.disclosed).dateView o.date t
  evidence o t := (p.date.fs p.bases.pg).TranscriptPair
    (front p n hash o.points o.disclosed).dateView o.date t
  sound _ _ h _ := p.date.sound p.bases.pg h

theorem single_application (x : BLSScalar) (z : Decor L N D) (b : ∀ i, Proofs L N i)
    (h : Accepted p n hash x z) (pairs : CompatPairs (setting p n hash) slots z b) :
    (∃ v, core p n hash z.1 (siblings b) = .inl v ∧
      (frame p n hash).JointWitness x z.1 v (plugin p n hash z.1 (siblings b))) ∨
    (frame p n hash).Alternative x z.1 (core p n hash z.1 (siblings b))
      (plugin p n hash z.1 (siblings b)) := by
  obtain ⟨hk,_,hd⟩ := factor p n hash z b pairs
  have gate : keyedCheck p x z.1.points = true := by
    unfold Accepted verify at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1
  exact knowledge (single p n hash) (oneDate p n hash) x z.1 ((b 0).1,(b 1).1)
    (b 2).1 gate hk hd (wired p n hash z.1) p.layout.unique
      (fun v _ _ => domains p n hash z.1 v.values)

end DeviceBinding.SharpVec.Replay

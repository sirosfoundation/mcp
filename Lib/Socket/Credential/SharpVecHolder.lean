-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SharpVecRepresentation

namespace Socket.Credential.SharpVec

open Star

variable {F G : Type} {L N D : ℕ} [Field F] [AddCommGroup G] [Module F G]

variable (s : Statement F G L N D)

def holderMap : F →ₗ[F] G where
  toFun t := t • s.bases.holderBase
  map_add' a b := add_smul a b _
  map_smul' t a := mul_smul t a _

def holderFirst (p : BbsSharp.HolderProof F) : G :=
  PS.reconstruct (holderMap s) s.points.blinded p.challenge p.response

def holderCompact [DecidableEq G] (_s : Statement F G L N D) :
    CompactFS (Statement F G L N D) (BbsSharp.HolderProof F) G F where
  checks z _ := decide (z.bases.holderBase ≠ 0)
  firstMsg z := holderFirst z
  chal _ p := p.challenge

theorem holder_pair [DecidableEq G] (a b : BbsSharp.HolderProof F)
    (h : (holderCompact s).TranscriptPair s a b) :
    BbsSharp.holderRead a b • s.bases.holderBase = s.points.blinded :=
  PS.reconstruct_pair (holderMap s) s.points.blinded h.2.2.2 h.2.2.1

theorem honest_holder_first (skBlind alpha c : F)
    (link : skBlind • s.bases.holderBase = s.points.blinded) :
    holderFirst s (BbsSharp.honestHolder skBlind alpha c) = alpha • s.bases.holderBase :=
  PS.reconstruct_honest (holderMap s) s.points.blinded skBlind link alpha c

theorem pair_projections [DecidableEq G] (a b : Proof F L N)
    (h : (compact s).TranscriptPair s a b) :
    (∀ i, (read a b).2.2.2.2.1 (s.layout.rev i) = s.disclosed i) ∧
    ∀ j, Opens s.bases.pg (s.points.commitments j)
      ((read a b).2.2.2.2.1 (s.layout.pos j), (read a b).2.2.2.2.2 j) := by
  obtain ⟨_,_,r,c⟩ := (represents s _).mp (pair_represents s a b h)
  exact ⟨fun i => congrFun r i, fun j => (congrFun c j).symm⟩

end Socket.Credential.SharpVec

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SharpVecAuthentication

namespace Socket.Credential.SharpVec

open Star

variable {F G : Type} {L N D : ℕ} [Field F] [AddCommGroup G] [Module F G]

variable (s : Statement F G L N D) (a b : Proof F L N)
    (u v : BbsSharp.HolderProof F)

local notation "W" => read a b

def disclosures : List (Fin L × F) := List.ofFn fun i => (s.layout.rev i, s.disclosed i)

/-- The only conditions on the installation identify the public inputs.
In particular, no assertion about the recovered vector is an assumption. -/
theorem reader_sound [DecidableEq G] [DecidableEq F] {Msg Out : Type} {P : ℕ}
    (X : Frame (s.bases.scheme (F := F)) G Msg Out P) (o : Out)
    (pg : X.pg = s.bases.pg) (points : X.commitments o = List.ofFn s.points.commitments)
    (indices : X.indices o = List.ofFn s.layout.pos)
    (shown : (X.disclosed o).map (fun i => (i.1,X.enc i.2)) = disclosures s)
    (x : F) (key : s.issuer = x • s.bases.issuerBase) (scope : X.pkOf o = s.issuer)
    (ha : (compact s).TranscriptPair s a b)
    (hu : (holderCompact s).TranscriptPair s u v) (keyed : s.points.B = x • s.points.A) :
    X.BoundTo x o ∧ X.CoreHolds x o (reader s a b u v) := by
  refine ⟨⟨scope.trans key, @Subsingleton.elim Unit _ (X.context o) ()⟩, ?_⟩
  obtain ⟨h₁,h₃⟩ := factors s a b u v x ha hu keyed
  unfold reader
  split
  next z =>
    rw [z,zero_smul] at h₁
    have nz := (of_decide_eq_true ha.1).1
    have e : x + W.1 = 0 := (smul_eq_zero.mp h₁).resolve_right nz
    have eq : -W.1 = x := (eq_neg_of_add_eq_zero_left e).symm
    exact congrArg (fun y : F => y • s.bases.issuerBase) eq
  next nz =>
    split
    next z => rw [z, zero_smul] at h₃; exact h₃
    next nz' =>
      obtain ⟨visible,opens⟩ := pair_projections s a b ha
      refine ⟨?_,?_,?_,authenticated s a b u v x ha hu keyed nz nz'⟩
      · rw [pg,points,List.forall₂_iff_get]
        refine ⟨by simp [vector],fun i hi _ => ?_⟩
        simp only [vector, List.get_eq_getElem, List.getElem_ofFn]
        exact opens ⟨i,by simpa only [List.length_ofFn] using hi⟩
      · rw [indices]
        simp only [vector, List.map_ofFn]
        rfl
      · intro j hj
        have h : (j.1, X.enc j.2) ∈ disclosures s := by
          rw [← shown]
          exact List.mem_map_of_mem hj
        obtain ⟨i,e⟩ := List.mem_ofFn.mp h
        have idx : s.layout.rev i = j.1 := congrArg Prod.fst e
        have val : s.disclosed i = X.enc j.2 := congrArg Prod.snd e
        change W.2.2.2.2.1 j.1 = X.enc j.2
        rw [← idx,visible,val]

end Socket.Credential.SharpVec

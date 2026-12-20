-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PSRepresentation

/-! # Special soundness for a compact PS committed disclosure proof

The pair must use the same public statement, the same randomized
points and the same recomputed announcement. The reader recovers
the whole vector, a publicly verifiable authenticator on that vector
and the actual openings, with blinding scalars in commitment order.
No signature randomness or signing key is supplied to the reader. -/

namespace Socket.Credential.PS

open Star

variable {F G H GT Context : Type} {L N D : ℕ}

structure Proof (F G : Type) (L N : ℕ) where
  points : Signature G
  challenge : F
  response : Secrets F L N

abbrev First (F G GT : Type) (N D : ℕ) := Signature G × Image F G GT N D

variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
  [AddCommGroup GT] [Module F GT] [DecidableEq G]
  (e : G →ₗ[F] H →ₗ[F] GT) (g : H) (pg : PedGens G)
  (x : Statement F G H Context L N D)

def fs : CompactFS (Statement F G H Context L N D) (Proof F G L N) (First F G GT N D) F where
  checks _ a := decide (a.points.1 ≠ 0)
  firstMsg s a := (a.points,reconstruct (rep e g pg s a.points.1) (target e g s a.points)
    a.challenge a.response)
  chal _ a := a.challenge

def read (a b : Proof F G L N) : Secrets F L N :=
  (a.challenge - b.challenge)⁻¹ • (a.response - b.response)

def openings (pos : Fin N → Fin L) (w : Secrets F L N) : Fin N → F × F :=
  fun i => (w.1 (pos i),w.2.2 i)

def extract (a b : Proof F G L N) : Vector F L (Signature G) :=
  let w := read a b
  ⟨List.ofFn (openings x.pos w),w.1,unmask a.points w.2.1⟩

def disclosures : List (Fin L × F) := List.ofFn fun i => (x.revealed i,x.values i)

theorem read_sound (a b : Proof F G L N) (h : (fs e g pg).TranscriptPair x a b) :
    let w := read a b
    verify e g x.pk w.1 (unmask a.points w.2.1) ∧
    w.1 ∘ x.revealed = x.values ∧ commitments pg x.pos w.1 w.2.2 = x.commitments := by
  obtain ⟨ha,_,same,diff⟩ := h
  have nz : a.points.1 ≠ 0 := of_decide_eq_true ha
  have points : a.points = b.points := congrArg Prod.fst same
  have E : reconstruct (rep e g pg x a.points.1) (target e g x a.points)
      a.challenge a.response =
      reconstruct (rep e g pg x b.points.1) (target e g x b.points) b.challenge b.response :=
    congrArg Prod.snd same
  rw [← points] at E
  have value : rep e g pg x a.points.1 (read a b) = target e g x a.points :=
    reconstruct_pair _ _ diff E
  obtain ⟨valid,msg,op⟩ := (represents e g pg x _ _).mp value
  exact ⟨unmask_correct e g nz valid,msg,op⟩

theorem extracted (a b : Proof F G L N) (h : (fs e g pg).TranscriptPair x a b) :
    let v := extract x a b
    List.Forall₂ (Opens pg) (List.ofFn x.commitments) v.ops ∧
    v.ops.map Prod.fst = (List.ofFn x.pos).map v.values ∧
    (∀ i ∈ disclosures x, v.values i.1 = i.2) ∧
    verify e g x.pk v.values v.witness := by
  obtain ⟨signature,values,holds⟩ := read_sound e g pg x a b h
  refine ⟨?_,?_,?_,signature⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [extract],fun i hi _ => ?_⟩
    simp only [extract,List.get_eq_getElem,List.getElem_ofFn]
    exact (congrFun holds ⟨i,by simpa only [List.length_ofFn] using hi⟩).symm
  · simp only [extract,List.map_ofFn]
    rfl
  · intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact congrFun values i

end Socket.Credential.PS

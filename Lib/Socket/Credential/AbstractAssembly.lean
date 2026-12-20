-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AbstractCommitment

/-! # Binding suffices for arbitrary opening randomizers

For every committed attribute keep the core's opening, which is also
an opening for every selected relation once the messages agree.
The witnesses are the actual local returns. Neither unique coins
nor an issuer's log nor a group equation is required. -/

namespace Socket.Credential.Disclosure.Abstract

open Independent OracleComp OracleSpec ENNReal

variable {F R U G PK A Context : Type} {L N P : ℕ}
  (X : Request F PK A Context L N P) (c : Commitment F R U G)
  (u : U) (pk : PK) (v : Fin N → G)

abbrev Evidence (R : Type) (i : Fin (P+1)) :=
  (Fin (X.arity i) → F × R) × X.Secret i

abbrev Readings (R : Type) := ∀ i, Option (Evidence X R i)

def Correct (i : Fin (P+1)) (e : Option (Evidence X R i)) :=
  ∃ x, e = some x ∧ Local X c u pk i v x.1 x.2

def extractAll (r : Readings X R) : Option (∀ i, Evidence X R i) :=
  if h : ∀ i, (r i).isSome then some (fun i => (r i).get (h i)) else none

def joined (q : ∀ i, Evidence X R i) : X.Witness × (Fin N → R) :=
  (⟨(q 0).2.1,(q 0).2.2,fun p => (q p.succ).2⟩,fun i => ((q 0).1 i).2)

def recover (r : Readings X R) := (extractAll X r).map (joined X)

def Returned (r : Readings X R) : Prop :=
  ∃ w b, recover X r = some (w,b) ∧ X.Valid pk w ∧ v = view X c u w b ∧
    ∀ i, Local X c u pk i v (openings X w b i) (X.secrets w i)

theorem read_all (r : Readings X R)
    (ok : ∀ i, Correct X c u pk v i (r i)) :
    ∃ q, extractAll X r = some q ∧ ∀ i, Local X c u pk i v (q i).1 (q i).2 := by
  have full : ∀ i, (r i).isSome := by
    intro i
    obtain ⟨x,hx,_⟩ := ok i
    rw [hx]
    rfl
  refine ⟨_,by rw [extractAll,dite_eq_left full],?_⟩
  intro i
  obtain ⟨x,hx,checks⟩ := ok i
  have eq : (r i).get (full i) = x := Option.some.inj ((Option.some_get _).trans hx)
  simpa only [eq] using checks

abbrev OpeningPair (F R : Type) := (F × R) × (F × R)

def Binding (a : OpeningPair F R) : Prop :=
  a.1.1 ≠ a.2.1 ∧ c.apply u a.1.1 a.1.2 = c.apply u a.2.1 a.2.2

def Win (out : Option (OpeningPair F R)) : Prop :=
  ∃ a, out = some a ∧ Binding c u a

variable [DecidableEq F]

/-- At most one comparison per occurrence of a commitment in a module. -/
def differences (q : ∀ i, Evidence X R i) : List (OpeningPair F R) :=
  (List.finRange P).flatMap fun p =>
    ((List.finRange (X.width p)).map fun j =>
      ((q 0).1 (X.select p j),(q p.succ).1 j)).filter fun a => decide (a.1.1 ≠ a.2.1)

def compareOpenings (r : Readings X R) : Option (OpeningPair F R) :=
  (extractAll X r).bind fun q => (differences X q).head?

theorem mem_differences (q : ∀ i, Evidence X R i) (a : OpeningPair F R) :
    a ∈ differences X q ↔ ∃ p j,
      ((q 0).1 (X.select p j),(q p.succ).1 j) = a ∧ a.1.1 ≠ a.2.1 := by
  simp only [differences,List.mem_flatMap,List.mem_finRange,true_and,List.mem_filter,
    decide_eq_true_eq,List.mem_map,exists_and_right]

theorem win_of_difference (r : Readings X R) (q : ∀ i, Evidence X R i)
    (ex : extractAll X r = some q) (ok : ∀ i, Local X c u pk i v (q i).1 (q i).2)
    (diff : differences X q ≠ []) : Win c u (compareOpenings X r) := by
  let a := (differences X q).head diff
  have mem : a ∈ differences X q := List.head_mem diff
  obtain ⟨p,j,eq,neq⟩ := (mem_differences X q a).mp mem
  refine ⟨a,?_,neq,?_⟩
  · rw [compareOpenings,ex,Option.bind_some,List.head?_eq_some_head diff]
  · rw [← eq]
    exact ((ok 0).1 (X.select p j)).symm.trans ((ok p.succ).1 j)

theorem agreement (r : Readings X R) (q : ∀ i, Evidence X R i)
    (ex : extractAll X r = some q) (ok : ∀ i, Local X c u pk i v (q i).1 (q i).2)
    (same : differences X q = []) : Returned X c u pk v r := by
  obtain ⟨start,sig,disc,atCol⟩ := ok 0
  let w := (joined X q).1
  let b := (joined X q).2
  have hv : X.Valid pk w := by
    refine ⟨sig,disc,?_⟩
    intro p
    have vals : (w.messages ∘ X.committed ∘ X.select p) =
        (fun j => ((q p.succ).1 j).1) := by
      funext j
      refine (atCol (X.select p j)).symm.trans ?_
      by_contra clash
      let a := ((q 0).1 (X.select p j),(q p.succ).1 j)
      have mem := (mem_differences X q a).mpr ⟨p,j,rfl,clash⟩
      rw [same] at mem
      contradiction
    rw [vals]
    exact (ok p.succ).2
  have binds : v = view X c u w b := by
    funext j
    refine (start j).trans ?_
    exact congrArg (fun m => c.apply u m ((q 0).1 j).2) (atCol j)

  refine ⟨w,b,?_,hv,binds,?_⟩
  · rw [recover,ex]
    rfl
  · rw [binds]
    exact valid_local X c u pk w hv b

theorem recover_or_binding (r : Readings X R)
    (ok : ∀ i, Correct X c u pk v i (r i)) :
    Returned X c u pk v r ∨ Win c u (compareOpenings X r) := by
  obtain ⟨q,ex,valid⟩ := read_all X c u pk v r ok
  by_cases same : differences X q = []
  · exact .inl (agreement X c u pk v r q ex valid same)
  · exact .inr (win_of_difference X c u pk v r q ex valid same)

theorem differences_length (q : ∀ i, Evidence X R i) :
    (differences X q).length ≤ ((List.finRange P).map X.width).sum := by
  rw [differences,List.length_flatMap]
  apply List.sum_le_sum
  intro p _
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map,List.length_finRange]

end Socket.Credential.Disclosure.Abstract

-- SPDX-License-Identifier: Apache-2.0
import Spec.Predicate.Family

/-!
Structural checks for zero-based positions before calling a predicate.
The number of entries and their widths are inputs from the selected
profile. The membership check makes no assertion about that profile.
-/

namespace Applications.Vectors
open Spec
set_option autoImplicit false

structure Wiring where
  length : Nat
  disclosed : List Nat
  committed : List Nat
  picks : List (List Nat)
  deriving Repr, DecidableEq

def inRange (n : Nat) (xs : List Nat) : Bool :=
  xs.all (fun i => decide (i < n)) && decide xs.Nodup

def Wiring.valid (v : Wiring) : Bool :=
  inRange v.length v.committed && inRange v.length v.disclosed &&
  v.disclosed.all (fun x => decide (x ∉ v.committed)) &&
  v.picks.all (inRange v.committed.length)

/-- Emit selected signed positions in the caller's order. No sorting,
deduplication or reuse of the first role's argument order. -/
def Wiring.lookup (v : Wiring) : Option (List (List Nat)) :=
  if v.valid then v.picks.mapM (fun is => is.mapM (fun i => v.committed[i]?)) else none

def ids {n : Nat} (xs : List (Fin n)) := xs.map Fin.val

def wiring {L N P : Nat} {width : Fin P → Nat} (D : List (Fin L))
    (J : Fin N → Fin L) (pick : ∀ j, Fin (width j) → Fin N) : Wiring :=
  ⟨L,ids D,ids (List.ofFn J),List.ofFn (fun j => ids (List.ofFn (pick j)))⟩

theorem inRange_ids {n : Nat} (xs : List (Fin n)) :
    inRange n (ids xs) = true ↔ xs.Nodup := by
  simp only [inRange,ids,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.nodup_map_iff Fin.val_injective]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact j.isLt

theorem separate_ids {n : Nat} (xs ys : List (Fin n)) :
    (ids xs).all (fun i => decide (i ∉ ids ys)) = true ↔ xs.Disjoint ys := by
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro ok i hi hj
    exact ok _ (List.mem_map_of_mem hi) (List.mem_map_of_mem hj)
  · intro ok i hi hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hj
    exact ok hx (Fin.val_injective eq ▸ hy)

theorem valid_iff {L N P : Nat} {width : Fin P → Nat} (D : List (Fin L))
    (J : Fin N → Fin L) (pick : ∀ j, Fin (width j) → Fin N) :
    (wiring D J pick).valid = true ↔
      Function.Injective J ∧ D.Nodup ∧ D.Disjoint (List.ofFn J) ∧
        ∀ j, Function.Injective (pick j) := by
  have size : (ids (List.ofFn J)).length = N := by simp [ids]
  simp only [Wiring.valid,wiring,Bool.and_eq_true,inRange_ids,List.nodup_ofFn,
    size,and_assoc]
  have dis := separate_ids D (List.ofFn J)
  simp only [List.all_eq_true] at dis
  simp only [List.all_eq_true,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,
    inRange_ids,List.nodup_ofFn]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr dis Iff.rfl

variable {F R U G Context : Type} {L N P : Nat}
    {f : Family F R U G Context L N P}

def ofRequest (r : Request f) := wiring (r.disclosed.map Prod.fst) r.committed r.pick

theorem request_valid (r : Request f) : (ofRequest r).valid = true :=
  (valid_iff _ _ _).mpr ⟨r.unique,r.distinct,r.disjoint,r.subset⟩

/-- A structural pass is enough to construct the typed request once
the profile, fixed dimensions, public inputs and disclosed values exist. -/
def requestOfValid (ctx : Context) (d : List (Fin L × F)) (j : Fin N → Fin L)
    (pick : ∀ i, Fin (f.width i) → Fin N) (pub : ∀ i, f.Public i)
    (h : (wiring (d.map Prod.fst) j pick).valid = true) : Request f :=
  let facts := (valid_iff _ _ _).mp h
  ⟨ctx,d,j,pick,pub,facts.1,facts.2.1,facts.2.2.1,facts.2.2.2⟩

private theorem eachLookup {A B C : Type} (x : List A) (f : A → B) (g : B → Option C)
    (out : A → C) (ok : ∀ i, g (f i) = some (out i)) :
    (x.map f).mapM g = some (x.map out) := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.mapM_cons,ok,ih]; rfl

theorem selected {width : Fin P → Nat} (D : List (Fin L))
    (J : Fin N → Fin L) (pick : ∀ j, Fin (width j) → Fin N)
    (h : (wiring D J pick).valid = true) :
    (wiring D J pick).lookup =
      some (List.ofFn fun j => ids (List.ofFn (J ∘ pick j))) := by
  rw [Wiring.lookup,ite_eq_left h]
  let g := fun i : Nat => (ids (List.ofFn J))[i]?
  have ok : ∀ i : Fin N, g i.val = some (J i).val := by
    intro i
    simp [g,ids]
  have entry (j : Fin P) :
      (ids (List.ofFn (pick j))).mapM g = some (ids (List.ofFn (J ∘ pick j))) := by
    rw [ids,eachLookup _ _ _ _ ok]
    simp only [List.map_ofFn,ids,Function.comp_def]
  have result := eachLookup (List.ofFn (id : Fin P → Fin P))
    (fun j => ids (List.ofFn (pick j))) (fun row => row.mapM g) _ entry
  simp only [List.map_ofFn,Function.comp_id] at result
  exact result

theorem inputs (r : Request f) (v : Fin N → G) :
    (ofRequest r).lookup = some (List.ofFn fun j =>
      ids (List.ofFn (Request.inputAt f r v j).positions)) :=
  selected _ _ _ (request_valid r)

end Applications.Vectors

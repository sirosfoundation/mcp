-- SPDX-License-Identifier: Apache-2.0
import Applications.Vectors.Wiring

/-! A raw list of indices has the shape of the typed input exactly
when the structural check succeeds. Selection reads record values at
signed positions and commitments at local slots. -/
namespace Applications.Vectors
open Spec
set_option autoImplicit false

private def bounded {n : Nat} {xs : List Nat} (ok : inRange n xs = true)
    (i : Fin xs.length) : Fin n :=
  ⟨xs.get i, of_decide_eq_true ((List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp ok).1) _ (xs.get_mem i))⟩

private theorem indices {n : Nat} {xs : List Nat} (ok : inRange n xs = true) :
    ids (List.ofFn (bounded ok)) = xs := by
  rw [ids,List.map_ofFn]
  exact List.ofFn_get xs

/-- Only the structural part of a request. The application supplies
the context, disclosed values and public predicate inputs. -/
def Wiring.Realized (w : Wiring) : Prop :=
  ∃ (d : List (Fin w.length)) (J : Fin w.committed.length → Fin w.length)
    (pick : ∀ i : Fin w.picks.length, Fin (w.picks.get i).length → Fin w.committed.length),
    wiring d J pick = w ∧ Function.Injective J ∧ d.Nodup ∧
      d.Disjoint (List.ofFn J) ∧ ∀ j, Function.Injective (pick j)

theorem realizable (w : Wiring) : w.valid = true ↔ w.Realized := by
  constructor
  · intro pass
    have facts := pass
    simp only [Wiring.valid, Bool.and_eq_true, and_assoc] at facts
    let d := List.ofFn (bounded facts.2.1)
    let J := bounded facts.1
    let ok := List.all_eq_true.mp facts.2.2.2
    let pick := fun i : Fin w.picks.length => bounded (ok _ (w.picks.get_mem i))
    have same : wiring d J pick = w := by
      have eq : (fun i : Fin w.picks.length => ids (List.ofFn (pick i))) = w.picks.get :=
        funext fun i => indices (ok _ (w.picks.get_mem i))
      rw [wiring,eq, List.ofFn_get]
      simp only [d,J,indices]
    exact ⟨d,J,pick,same,(valid_iff _ _ _).mp (same.symm ▸ pass)⟩
  · rintro ⟨d,J,pick,same,good⟩
    exact same ▸ (valid_iff d J pick).mpr good

def readRows {A : Type} (data : List A) (rows : List (List Nat)) : Option (List (List A)) :=
  rows.mapM fun row => row.mapM fun i => data[i]?

def Wiring.fetch {A B : Type} (w : Wiring) (record : List A) (commitments : List B) :
    Option (List (List A) × List (List B)) := do
  guard (record.length = w.length ∧ commitments.length = w.committed.length)
  let positions ← w.lookup
  let values ← readRows record positions
  let selected ← readRows commitments w.picks
  return (values, selected)

private theorem traverse {A B : Type} {n : Nat} (xs : Fin n → A)
    (k : A → Option B) (out : Fin n → B) (ok : ∀ i, k (xs i) = some (out i)) :
    (List.ofFn xs).mapM k = some (List.ofFn out) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.mapM_cons, ok, ih _ _ (fun i => ok i.succ),
      List.ofFn_succ]
    rfl

theorem read_all {A : Type} {n p : Nat} {width : Fin p → Nat}
    (values : Fin n → A) (sel : ∀ i, Fin (width i) → Fin n) :
    readRows (List.ofFn values) (List.ofFn fun i => ids (List.ofFn (sel i))) =
      some (List.ofFn fun i => List.ofFn (values ∘ sel i)) := by
  apply traverse
  intro i
  dsimp only [ids]
  rw [List.map_ofFn]
  apply traverse
  intro j
  simp

variable {F R U G Context : Type} {L N P : Nat}
    {f : Family F R U G Context L N P}

theorem fetch_inputs (r : Request f) (m : Fin L → F) (v : Fin N → G) :
    (ofRequest r).fetch (List.ofFn m) (List.ofFn v) =
      some (List.ofFn (fun j => List.ofFn (m ∘ r.committed ∘ r.pick j)),
            List.ofFn (fun j => List.ofFn (Request.inputAt f r v j).selected)) := by
  have len : (ofRequest r).committed.length = N := by simp [ofRequest,wiring,ids]
  rw [Wiring.fetch, inputs r v]
  simp [len,show (ofRequest r).length = L from rfl,guard,read_all]
  have slots : readRows (List.ofFn v) (ofRequest r).picks =
      some (List.ofFn fun i => List.ofFn (v ∘ r.pick i)) := read_all v r.pick
  rw [slots]
  rfl

theorem feeds {a : Core F R U G Context L N} (r : Request f)
    (pk : a.Key) (m : Fin L → F) (auth : a.Auth) (aux : ∀ j, f.Aux j) (v : Fin N → G)
    (ok : Claim f a r pk m auth aux) (xs : List (List F)) (ys : List (List G))
    (got : (ofRequest r).fetch (List.ofFn m) (List.ofFn v) = some (xs,ys)) (j : Fin P) :
    ∃ row, xs[j.val]? = some row ∧ ys[j.val]? = some (List.ofFn (Request.inputAt f r v j).selected) ∧
      f.predicate j (Request.inputAt f r v j).positions (Request.inputAt f r v j).input row (aux j) := by
  rw [fetch_inputs] at got
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
  refine ⟨List.ofFn (m ∘ r.committed ∘ r.pick j), ?_, ?_, ok.2.2 j⟩ <;> simp

end Applications.Vectors

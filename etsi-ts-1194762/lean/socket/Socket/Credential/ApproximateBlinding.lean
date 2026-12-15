-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.RetainedBlinding
import Socket.Credential.LocalParameters
import Socket.Credential.AdaptiveSession

/-! # Hiding losses with a single common setup

The commitment parameters are public and drawn once. The fees are
distances of public single-coordinate laws with that same setup
distribution. They do not require pointwise security for every
parameter. Coordinates whose randomizers stay visible must keep
the same messages. -/

namespace Socket.Credential.Disclosure.Abstract.Commitment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G : Type} {N : ℕ}
    (c : Commitment F R U G) (keep : Fin N → Bool) (pad : R)

def single (a : F) : ProbComp (U × G) :=
  exposed c.setup (fun u => c.apply u a <$> c.coins u)

def records (a : Fin N → F) : ProbComp (U × (Fin N → G × R)) :=
  exposed c.setup (fun u => record c keep pad u a <$> c.tape N u)

def fill (a : Fin N → F) (i : Fin N) (s : U × G) :
    ProbComp (U × (Fin N → G × R)) :=
  (fun t => (s.1,Function.update (record c keep pad s.1 a t) i (s.2,pad))) <$>
    c.tape N s.1

theorem outside (a b : Fin N → F) (i : Fin N) (agree : ∀ j, j ≠ i → a j = b j) :
    fill c keep pad a i = fill c keep pad b i := by
  funext s
  unfold fill
  refine congrArg (fun f => f <$> c.tape N s.1) ?_
  funext t
  refine Prod.ext rfl (funext fun j => ?_)
  dsimp only
  by_cases h : j = i
  · subst j
    rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne h]
    simp only [record,agree j h]

theorem replace (a : Fin N → F) (i : Fin N) (unseen : keep i = false)
    (u : U) (t : Fin N → R) (r : R) :
    Function.update (record c keep pad u a t) i (c.apply u (a i) r,pad) =
      record c keep pad u a (Function.update t i r) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self,record,mark,unseen,Bool.false_eq_true,ite_false]
  · simp only [Function.update_of_ne h,record]

theorem rebuild (a : Fin N → F) (i : Fin N) (unseen : keep i = false) :
    (single c (a i) >>= fill c keep pad a i) =ᵈ records c keep pad a := by
  simp only [single,records,exposed,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def, fill]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  have h := (install_parameter (S := fun _ : Fin N => R)
    (fun _ => c.coins u) i).map (fun r => (u,record c keep pad u a r))
  simpa only [replace c keep pad a i unseen,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,pure_bind,tape] using h

theorem onePayment (a b : Fin N → F) (i : Fin N) (agree : ∀ j, j ≠ i → a j = b j)
    (kept : keep i = true → a i = b i) :
    distance (records c keep pad a) (records c keep pad b) ≤
      distance (single c (a i)) (single c (b i)) := by
  cases h : keep i with
  | true =>
    have eq : a = b := funext fun j => by
      by_cases hj : j = i
      · exact hj.symm ▸ kept h
      · exact agree j hj
    rw [eq,distance_self]
    exact zero_le
  | false =>
    let : MeasurableSpace (U × (Fin N → G × R)) := ⊤
    refine (measureETVDist_congr (rebuild c keep pad a i h).symm
      (rebuild c keep pad b i h).symm).trans_le ?_
    rw [outside c keep pad a b i agree]
    exact Session.postprocess _ _ _


/-- Each changed slot pays for just its own public commitment,
independently of how many predicates read that slot. -/
theorem vectorPayment (a b : Fin N → F) (kept : ∀ j, keep j = true → a j = b j) :
    distance (records c keep pad a) (records c keep pad b) ≤
      ∑ i, distance (single c (a i)) (single c (b i)) := by
  let : MeasurableSpace (U × (Fin N → G × R)) := ⊤
  let change := fun (s : Finset (Fin N)) (j : Fin N) => if j ∈ s then b j else a j
  have H (s : Finset (Fin N)) :
      distance (records c keep pad a) (records c keep pad (change s)) ≤
        ∑ i ∈ s, distance (single c (a i)) (single c (b i)) := by
    induction s using Finset.induction_on with
    | empty => simp [change,distance_self]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,add_comm]
      refine (measureETVDist_triangle _ (records c keep pad (change s)) _).trans
        (add_le_add ih ?_)
      have same : ∀ j, j ≠ i → change s j = change (insert i s) j := by
        intro j hj
        simp [change,hj]
      have k : keep i = true → change s i = change (insert i s) i := by
        simpa [change,hi] using kept i
      have one := onePayment c keep pad _ _ i same k
      rw [show change s i = a i by simp [change,hi],
        show change (insert i s) i = b i by simp [change]] at one
      exact one
  simpa [change] using H Finset.univ

end Socket.Credential.Disclosure.Abstract.Commitment

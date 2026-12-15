-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ApproximateBlinding

/-! # Opening the unchanged coordinates without extra loss

Consider two fixed message vectors under one public setup. For any
coordinate at which they agree, one can redraw the commitment and
reveal its randomizer. The resulting law is exactly the original
experiment with that opening exposed. This uses fresh conditional
randomness for each coordinate and requires no hiding property. -/

namespace Socket.Credential.Disclosure.Abstract.Commitment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G : Type} {N : ℕ} (c : Commitment F R U G)
    (keep : Fin N → Bool) (pad : R)

abbrev Panel (U G R : Type) (N : ℕ) := U × (Fin N → G × R)

def renew (i : Fin N) (m : F) (z : Panel U G R N) : ProbComp (Panel U G R N) :=
  (fun r => (z.1,Function.update z.2 i (c.apply z.1 m r,r))) <$> c.coins z.1

theorem refresh_update (a : Fin N → F) (i : Fin N) (u : U) (t : Fin N → R) (r : R) :
    Function.update (record c keep pad u a t) i (c.apply u (a i) r,r) =
      record c (Function.update keep i true) pad u a (Function.update t i r) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self,record,mark,ite_true]
  · simp only [Function.update_of_ne h,record,mark]

theorem refreshed (a : Fin N → F) (i : Fin N) :
    (records c keep pad a >>= renew c i (a i)) =ᵈ
      records c (Function.update keep i true) pad a := by
  simp only [records,exposed,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def,renew]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  have h := (resample (S := fun _ : Fin N => R)
    (fun _ => c.coins u) i).map
      (fun r => (u,record c (Function.update keep i true) pad u a r))
  simpa only [refresh_update c keep pad a i,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,pure_bind,tape] using h

theorem refresh_cost (a b : Fin N → F) (i : Fin N) (eq : a i = b i) :
    distance (records c (Function.update keep i true) pad a)
      (records c (Function.update keep i true) pad b) ≤
    distance (records c keep pad a) (records c keep pad b) := by
  let : MeasurableSpace (Panel U G R N) := ⊤
  refine (measureETVDist_congr (refreshed c keep pad a i).symm
    (refreshed c keep pad b i).symm).trans_le ?_
  rw [eq]
  exact Session.postprocess _ _ _


/-- The observer sees the common parameters and all commitments. -/
def shownVector (a : Fin N → F) : ProbComp (U × (Fin N → G)) :=
  exposed c.setup fun u => c.vector u a <$> c.tape N u

theorem noRecord (a : Fin N → F) :
    records c (fun _ => false) pad a =
      (fun z => (z.1,fun j => (z.2 j,pad))) <$> shownVector c a := by
  simp only [records,exposed,shownVector,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def]
  rfl

theorem forgetRecord (a : Fin N → F) :
    (fun z => (z.1,fun j => (z.2 j).1)) <$> records c keep pad a =
      shownVector c a := by
  simp only [records,exposed,shownVector,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def]
  rfl

theorem liftRecords (a b : Fin N → F) (agree : ∀ i, keep i = true → a i = b i) :
    distance (records c keep pad a) (records c keep pad b) ≤
      distance (shownVector c a) (shownVector c b) := by
  let sel := fun (s : Finset (Fin N)) (j : Fin N) => if j ∈ s then keep j else false
  have H (s : Finset (Fin N)) :
      distance (records c (sel s) pad a) (records c (sel s) pad b) ≤
        distance (shownVector c a) (shownVector c b) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : sel ∅ = fun _ => false := by funext j; simp [sel]
      rw [e,noRecord,noRecord]
      exact distance_map _ _ _
    | @insert i s hi ih =>
      have eq : sel (insert i s) = Function.update (sel s) i (keep i) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [sel]
        · simp [sel,h]
      rw [eq]
      cases ci : keep i with
      | true => exact (refresh_cost c (sel s) pad a b i (agree i ci)).trans ih
      | false =>
        have same : Function.update (sel s) i false = sel s := by
          have e : sel s i = false := by simp [sel,hi]
          rw [← e,Function.update_eq_self]
        rw [same]
        exact ih
  simpa [sel] using H Finset.univ

/-- Revealing precisely the common openings preserves the full
statistical distance of the visible commitment vectors. -/
theorem opening_distance (a b : Fin N → F) (agree : ∀ i, keep i = true → a i = b i) :
    distance (records c keep pad a) (records c keep pad b) =
      distance (shownVector c a) (shownVector c b) := by
  refine le_antisymm (liftRecords c keep pad a b agree) ?_
  rw [← forgetRecord c keep pad a,← forgetRecord c keep pad b]
  exact distance_map _ _ _

end Socket.Credential.Disclosure.Abstract.Commitment

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.JointSetupTape
import Socket.Credential.LocalChallenge

/-! # Public auxiliary input for one coordinate

Remove the challenged coordinate from the public tuple. A single
fresh draw from the local setup reinstates it. The law below is joint
in the common parameter and the whole reinstated tuple. It has no
condition on the public recoverability of any setup coins. -/

namespace Socket.Credential.Independent

open OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {n : ℕ} {S : Fin n → Type} {U X Y W : Type}

abbrev Others (S : Fin n → Type) (i : Fin n) := (j : Fin n) → j ≠ i → S j

def omitAt (i : Fin n) (s : Parameters S) : Others S i :=
  fun j _ => s j

def insertAt (i : Fin n) (v : Others S i) (a : S i) : Parameters S :=
  fun j => if h : j = i then h.symm ▸ a else v j h

@[simp] theorem givenAt (i : Fin n) (v : Others S i) (a : S i) :
    insertAt i v a i = a := by simp [insertAt]

@[simp] theorem omit_insert (i : Fin n) (v : Others S i) (a : S i) :
    omitAt i (insertAt i v a) = v := by
  funext j h
  simp only [omitAt,insertAt,dite_eq_right h]

@[simp] theorem insert_omit (i : Fin n) (s : Parameters S) :
    insertAt i (omitAt i s) (s i) = s := by
  funext j
  by_cases h : j = i
  · subst j
    rw [givenAt]
  · simp only [insertAt,dite_eq_right h,omitAt]

theorem update_eq (i : Fin n) (s : Parameters S) (a : S i) :
    insertAt i (omitAt i s) a = Function.update s i a := by
  funext j
  by_cases h : j = i
  · subst j
    rw [givenAt,Function.update_self]
  · simp only [insertAt,dite_eq_right h,omitAt,Function.update_of_ne h]

variable (p : ProbComp U) (q : U → (j : Fin n) → ProbComp (S j))

def auxiliary (i : Fin n) : ProbComp (U × Others S i) := do
  let u ← p
  let s ← packages (q u)
  pure (u,omitAt i s)

theorem restore (i : Fin n) :
    (do let z ← auxiliary p q i
        let a ← q z.1 i
        pure (z.1,insertAt i z.2 a)) =ᵈ
      (do let u ← p
          Prod.mk u <$> packages (q u)) := by
  simp only [auxiliary,bind_assoc,pure_bind,update_eq]
  refine EvalDistEq.bind_right _ fun u => ?_
  have h := (resample (q u) i).map (Prod.mk u)
  simpa only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] using h

/-- The extra parameters can inform the selection of a statement.
They do not change the local verification or witness relation. -/
def withOthers (i : Fin n) (f : Individual.Task U (S i) X Y W) :
    Individual.Task (U × Others S i) (S i) X Y W where
  setup z := f.setup z.1
  check z := f.check z.1
  relation z := f.relation z.1

theorem expose (i : Fin n) :
    (do let u ← p
        let s ← packages (q u)
        pure ((u,omitAt i s),s i)) =ᵈ
      (do let z ← auxiliary p q i
          Prod.mk z <$> q z.1 i) := by
  have H := (restore p q i).symm.map (fun x => ((x.1,omitAt i x.2),x.2 i))
  simp only [map_bind,Functor.map_map,map_pure,omit_insert,givenAt] at H
  simpa only [map_eq_bind_pure_comp,Function.comp_def] using H

end Socket.Credential.Independent

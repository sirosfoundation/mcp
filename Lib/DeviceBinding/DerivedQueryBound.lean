-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Slot.Derived

/-! # Tuple query accounting for the frozen derived-oracle translation -/

open OracleComp OracleSpec

namespace DeviceBinding

variable {H Root Index Word Out : Type}

/-- The source queries that become tuple queries. -/
private def isDerivedRootQuery (t : (Nat ⊕ H) ⊕ (Root × Index)) : Bool :=
  match t with
  | .inl (.inr _) => true
  | _ => false

variable [DecidableEq Root] [DecidableEq Index] [SampleableType Word] [Inhabited Word]

private theorem translateImpl_queryBound
    (t : (Socket.TwoSpec H Root Index Word).Domain)
    (s : Socket.Cache Root (Index → Word) × Socket.Cache (Root × Index) Word) :
    IsQueryBoundP ((Socket.translateImpl t).run s) (fun u => u.isRight = true)
      (if isDerivedRootQuery t = true then 1 else 0) := by
  rcases t with (k | h) | r
  · simp only [Socket.translateImpl, isDerivedRootQuery, Bool.false_eq_true, ite_false,
      StateT.run_lift]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 fun hn => by simp at hn)
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [Socket.translateImpl, isDerivedRootQuery, ite_true]
    exact (isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos)
      fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [Socket.translateImpl, isDerivedRootQuery, Bool.false_eq_true, ite_false]
    cases hr : s.1 r.1 with
    | some row =>
        simp only [StateT.run, hr]
        exact isQueryBoundP_pure _ _ 0
    | none =>
        cases hw : s.2 r with
        | some w =>
            simp only [StateT.run, hr, hw]
            exact isQueryBoundP_pure _ _ 0
        | none =>
            simp only [StateT.run, hr, hw]
            exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_isRight ($ᵗ Word))
              (fun _ => isQueryBoundP_pure _ _ 0)

/-- A translated root query costs one tuple query. A derivation query reads a cached row or
uses local uniform coins, so the tuple-query budget is the original root-query budget. -/
theorem derivedTranslate_queryBound (P : OracleComp (Socket.TwoSpec H Root Index Word) Out)
    (q : Nat) (hq : IsQueryBoundP P (· matches .inl (.inr _)) q) :
    IsQueryBoundP (Socket.translate P) (fun t => t.isRight = true) q := by
  unfold Socket.translate
  rw [isQueryBoundP_map_iff]
  have hq' : IsQueryBoundP P (fun t => isDerivedRootQuery t = true) q := by
    refine (isQueryBoundP_congr_pred (p' := (· matches .inl (.inr _))) ?_).2 hq
    rintro ((k | h) | r) <;> rfl
  exact IsQueryBoundP.simulateQ_run_StateT_of_step hq' translateImpl_queryBound _

end DeviceBinding

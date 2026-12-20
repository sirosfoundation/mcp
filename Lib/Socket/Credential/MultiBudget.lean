-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiService

/-! No assumption that the observer respects the caps or chooses
permitted messages. The controller checks them before each operation. -/
namespace Socket.Credential.MultiUser.Tree

theorem budget_mono {n : ℕ} {M R Q Y A : Type} {a : Roster n M}
    (p : Tree n M R Q Y A a) (s c : ℕ) {u v : ℕ}
    (hp : budget p s c) (hu : s ≤ u) (hv : c ≤ v) : budget p u v := by
  induction p generalizing s c u v with
  | done => exact trivial
  | toss _ _ ih | «show» _ _ _ _ _ ih =>
    rw [budget] at hp ⊢
    exact fun x => ih x _ _ (hp x) hu hv
  | issue _ _ ih =>
    rw [budget] at hp ⊢
    exact ⟨by omega,fun x => ih x _ _ (hp.2 x) (by omega) hv⟩
  | enroll _ _ _ _ _ ih jh =>
    rw [budget] at hp ⊢
    exact ⟨ih _ _ hp.1 hu hv,jh _ _ hp.2 hu hv⟩
  | reveal _ _ _ _ _ ih =>
    rw [budget] at hp ⊢
    exact ⟨by omega,fun x => ih x _ _ (hp.2 x) hu (by omega)⟩

end Socket.Credential.MultiUser.Tree

namespace Socket.Credential.MultiUser.Port
open Socket.Credential.MultiUser.Tree
variable {P : Port} {n : ℕ} {S : Type}
def Checked (k : P.Continue n S) : Prop :=
  ∀ z, permits P.admit P.ready (k z) ∧ budget (k z) z.cap.issues z.cap.corruptions

set_option maxHeartbeats 1500000 in
theorem checkedAct (z : P.State n S) (hear : P.Answer → S) (k : P.Continue n S)
    (ih : Checked k) (request : P.Ask n) :
    permits P.admit P.ready (act z hear k request) ∧
    budget (act z hear k request) z.cap.issues z.cap.corruptions := by
  classical
  cases request with
  | skip => exact ih _
  | issue m =>
    rw [act]
    split
    · exact ih _
    · dsimp only
      split
      · rename_i h
        rw [permits,budget]
        exact ⟨⟨h,fun _ => (ih _).1⟩,by omega,fun _ => (ih _).2⟩
      · refine ⟨(ih _).1,?_⟩
        exact Tree.budget_mono _ _ _ (ih _).2 (Nat.sub_le _ _) le_rfl
  | reserve i m =>
    rw [act]
    split
    · dsimp only
      split
      · rename_i ok
        rw [permits,budget]
        exact ⟨⟨ok,(ih _).1,(ih _).1⟩,(ih _).2,(ih _).2⟩
      · exact ih _
    · exact ih _
  | lookup a =>
    rw [act]
    split
    · exact ih _
    · rw [permits,budget]
      exact ⟨fun _ => (ih _).1,fun _ => (ih _).2⟩
  | display i q =>
    rw [act]
    dsimp only
    split
    · exact ih _
    · split
      · exact ih _
      · split
        · rename_i ok
          rw [permits,budget]
          exact ⟨⟨ok,fun _ => (ih _).1⟩,fun _ => (ih _).2⟩
        · exact ih _
  | corrupt i =>
    rw [act]
    dsimp only
    split
    · split <;> exact ih _
    · split
      · rename_i ok
        rw [permits,budget]
        exact ⟨⟨ok.2,fun _ => (ih _).1⟩,ok.1,fun _ => (ih _).2⟩
      · exact ih _

theorem checked (xs : List (P.Step n S)) : Checked (compile xs) := by
  induction xs with
  | nil => intro z; simp [compile,permits,budget]
  | cons x xs ih =>
    intro z
    rw [compile,permits,budget]
    exact ⟨fun u => (checkedAct z (x.hear u.2) _ ih u.1).1,
      fun u => (checkedAct z (x.hear u.2) _ ih u.1).2⟩

end Socket.Credential.MultiUser.Port

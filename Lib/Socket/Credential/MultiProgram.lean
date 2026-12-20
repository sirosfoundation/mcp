-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.AdaptiveSession

/-! A mixed service as a finite interaction tree. Pending slots are indexed
by their public request, never by the reply. A successful enrollment
introduces a pending slot and first disclosure consumes it. -/
namespace Socket.Credential.MultiUser
open OracleComp OracleSpec ENNReal

inductive Tree (n : ℕ) (M R Q Y A : Type) : (Fin n → Option M) → Type 1 where
  | done {a} (z : A) : Tree n M R Q Y A a
  | toss {a} {X : Type} (p : ProbComp X) (k : X → Tree n M R Q Y A a) :
      Tree n M R Q Y A a
  | issue {a} (m : M) (k : Option R → Tree n M R Q Y A a) : Tree n M R Q Y A a
  | enroll {a} (i : Fin n) (m : M) (unused : a i = none)
      (yes : Tree n M R Q Y A (Function.update a i (some m)))
      (no : Tree n M R Q Y A a) : Tree n M R Q Y A a
  | show {a} (i : Fin n) (m : M) (active : a i = some m) (q : Q)
      (k : Y → Tree n M R Q Y A a) : Tree n M R Q Y A a
  | reveal {a} (i : Fin n) (m : M) (active : a i = some m) (fallback : A)
      (k : R → Tree n M R Q Y A (Function.update a i none)) : Tree n M R Q Y A a

inductive Entry (n : ℕ) (M R : Type) where
  | direct (m : M) (r : Option R)
  | reserve (i : Fin n) (m : M) (r : Option R)
  | release (i : Fin n) (m : M) (r : R)

abbrev Journal (n : ℕ) (M R : Type) := List (Entry n M R)

variable {n : ℕ} {M R Q Y A B : Type} {a : Fin n → Option M}

def record (m : M) (r : Option R) (l : List M) := if r.isSome then m :: l else l

def entitled : Journal n M R → List M
  | [] => []
  | .direct m r :: t => record m r (entitled t)
  | .reserve _ _ _ :: t => entitled t
  | .release _ m _ :: t => m :: entitled t

namespace Tree
variable (sign : M → ProbComp (Option R)) (present : M → Option R → Q → ProbComp Y)
    (finish : A → Journal n M R → ProbComp B)

def play : {a : Fin n → Option M} → Tree n M R Q Y A a →
    (Fin n → Option R) → Journal n M R → ProbComp B
  | _, .done z, _, j => finish z j
  | _, .toss p k, v, j => p >>= fun x => play (k x) v j
  | _, .issue m k, v, j => sign m >>= fun r => play (k r) v (.direct m r :: j)
  | _, .enroll i m _ yes no, v, j => sign m >>= fun r =>
      match r with
      | none => play no v (.reserve i m none :: j)
      | some x => play yes (Function.update v i (some x)) (.reserve i m (some x) :: j)
  | _, .show i m _ q k, v, j => present m (v i) q >>= fun y => play (k y) v j
  | _, .reveal i m _ z k, v, j =>
      match v i with
      | none => finish z j
      | some x => play (k x) (Function.update v i none) (.release i m x :: j)

def budget : {a : Fin n → Option M} → Tree n M R Q Y A a → ℕ → ℕ → Prop
  | _, .done _, _, _ => True
  | _, .toss _ k, s, c => ∀ x, budget (k x) s c
  | _, .issue _ k, s, c => 0 < s ∧ ∀ x, budget (k x) (s-1) c
  | _, .enroll _ _ _ yes no, s, c => budget yes s c ∧ budget no s c
  | _, .show _ _ _ _ k, s, c => ∀ y, budget (k y) s c
  | _, .reveal _ _ _ _ k, s, c => 0 < c ∧ ∀ x, budget (k x) s (c-1)

theorem play_bind (p : Tree n M R Q Y A a) (v : Fin n → Option R)
    (j : Journal n M R) {Z : Type} (f : B → ProbComp Z) :
    (play sign present finish p v j >>= f) =
      play sign present (fun z l => finish z l >>= f) p v j := by
  induction p generalizing v j with
  | done => rfl
  | toss _ _ ih | issue _ _ ih | «show» _ _ _ _ _ ih =>
    rw [play,play,bind_assoc]
    exact bind_congr fun x => ih x _ _
  | enroll _ _ _ _ _ ih jh =>
    rw [play,play,bind_assoc]
    apply bind_congr
    rintro (_|x)
    · exact jh _ _
    · exact ih _ _
  | reveal i _ _ _ _ ih =>
    rw [play,play]
    cases v i with
    | none => rfl
    | some x => exact ih x _ _

end Tree
end Socket.Credential.MultiUser

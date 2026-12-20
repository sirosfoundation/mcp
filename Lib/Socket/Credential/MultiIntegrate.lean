-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiPending
import Socket.Credential.MultiClient

/-! Backward integration of the private replies. In an ideal show the
reserved signature is no longer an input. An enrollment is still signed
eagerly, with the original joint refusal and credential distribution. -/
namespace Socket.Credential.MultiUser.Tree
open OracleComp OracleSpec ENNReal
variable {n : ℕ} {M R Q Y A B : Type} {a : Roster n M}
variable (sign : M → ProbComp (Option R)) (draw : M → ProbComp R)
    (grant : M → ProbComp Bool) (mock : M → Q → ProbComp Y)
    (finish : A → List M → ProbComp B)

def frozen (p : Tree n M R Q Y A a) (j : Journal n M R) : ProbComp B :=
  latent draw a >>= fun v =>
    play sign (fun m _ => mock m) (fun z l => finish z (entitled l)) p v j

local notation "F" => frozen sign draw mock finish
variable (j : Journal n M R)

theorem frozen_done (z : A) :
    F (.done (a:=a) z) j =ᵈ finish z (entitled j) := by
  simp only [frozen,play]
  exact EvalDistEq.bind_const _ _

theorem frozen_toss {X : Type} (p : ProbComp X) (k : X → Tree n M R Q Y A a) :
    F (.toss p k) j =ᵈ (p >>= fun x => F (k x) j) := by
  simp only [frozen,play]
  exact EvalDistEq.bind_bind_swap _ _ _

theorem frozen_issue (m : M) (k : Option R → Tree n M R Q Y A a) :
    F (.issue m k) j =ᵈ (sign m >>= fun r => F (k r) (.direct m r :: j)) := by
  simp only [frozen,play]
  exact EvalDistEq.bind_bind_swap _ _ _

theorem frozen_show (i : Fin n) (m : M) (act : a i = some m)
    (q : Q) (k : Y → Tree n M R Q Y A a) :
    F (.show i m act q k) j =ᵈ (mock m q >>= fun r => F (k r) j) := by
  simp only [frozen,play]
  exact EvalDistEq.bind_bind_swap _ _ _

theorem blindJournal (p : Tree n M R Q Y A a) (v : Vault n R)
    (j' : Journal n M R) (h : entitled j = entitled j') :
    play sign (fun m _ => mock m) (fun z l => finish z (entitled l)) p v j =
    play sign (fun m _ => mock m) (fun z l => finish z (entitled l)) p v j' := by
  induction p generalizing v j j' with
  | done => rw [play,play,h]
  | toss _ _ ih | «show» _ _ _ _ _ ih =>
    rw [play,play]
    exact bind_congr fun x => ih x _ _ _ h
  | issue _ _ ih =>
    rw [play,play]
    exact bind_congr fun x => ih x _ _ _ (by rw [entitled,entitled,h])
  | enroll _ _ _ _ _ ih jh =>
    rw [play,play]
    apply bind_congr
    rintro (_|r)
    · exact jh _ _ _ h
    · exact ih _ _ _ h
  | reveal i _ _ _ _ ih =>
    rw [play,play]
    cases v i with
    | none => rw [h]
    | some x => exact ih x _ _ _ (by rw [entitled,entitled,h])

def mixture (m : M) : ProbComp (Option R) :=
  grant m >>= fun ok => if ok then some <$> draw m else pure none

theorem frozen_enroll (i : Fin n) (m : M) (free : a i = none)
    (yes : Tree n M R Q Y A (Function.update a i (some m)))
    (no : Tree n M R Q Y A a) (eq : sign m =ᵈ mixture draw grant m) :
    F (.enroll i m free yes no) j =ᵈ
      (grant m >>= fun b => if b then F yes j else F no j) := by
  simp only [frozen,play]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.trans (EvalDistEq.bind eq (fun _ => EvalDistEq.rfl)) ?_
  rw [mixture,bind_assoc]
  refine EvalDistEq.bind_right _ fun b => ?_
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false,pure_bind]
    refine EvalDistEq.bind_right _ fun v => ?_
    rw [blindJournal sign mock finish (.reserve i m none :: j) no v j rfl]
  | true =>
    simp only [ite_true,bind_map_left]
    have h := replaceSlot draw a i (some m)
      (fun v => play sign (fun m _ => mock m) (fun z l => finish z (entitled l)) yes v j)
    simp only [coordinate,bind_map_left] at h
    refine EvalDistEq.trans ?_ h
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun v => EvalDistEq.bind_right _ fun r => ?_
    rw [blindJournal sign mock finish (.reserve i m (some r) :: j) yes _ j rfl]

theorem frozen_reveal (i : Fin n) (m : M) (act : a i = some m)
    (fallback : A) (k : R → Tree n M R Q Y A (Function.update a i none)) :
    F (.reveal i m act fallback k) j =ᵈ
    (draw m >>= fun x => F (k x) (.release i m x :: j)) := by
  let f := fun (r : Option R) (v : Vault n R) => match r with
    | none => finish fallback (entitled j)
    | some x => play sign (fun m _ => mock m) (fun z l => finish z (entitled l))
        (k x) v (.release i m x :: j)
  simp only [frozen,play]
  exact revealSlot draw a i m act f

end Socket.Credential.MultiUser.Tree

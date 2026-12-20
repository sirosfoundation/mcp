-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiClientLaw

/-! An initial supplement remains the oldest log row including after a refusal. -/
namespace Socket.Credential.MultiUser.Tree
open Socket.Credential Star Socket OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


variable {M R Q Y A B : Type} {n : ℕ}
    (sign : M → ProbComp (Option R)) (grant : M → ProbComp Bool)
    (mock : M → Q → ProbComp Y) (finish : A → ProbComp B)
local notation "F" => (fun a l => (fun x => (x,l)) <$> finish a)

theorem suffix {a : Fin n → Option M} (z : Tree n M R Q Y A a) (l t : List M) :
    delayed sign grant mock F z (l ++ t) =
      (fun r => (r.1,r.2 ++ t)) <$> delayed sign grant mock F z l := by
  induction z generalizing l with
  | done b => rw [delayed,delayed,Functor.map_map]
  | toss _ _ ih | «show» _ _ _ _ _ ih =>
    rw [delayed,delayed,map_bind]
    exact bind_congr fun x => ih x l
  | enroll _ _ _ _ _ ih jh =>
    rw [delayed,delayed,map_bind]
    apply bind_congr
    intro b
    cases b
    · exact jh l
    · exact ih l
  | issue m k ih =>
    rw [delayed,delayed,map_bind]
    apply bind_congr
    intro r
    have H : record m r (l ++ t) = record m r l ++ t := by cases r <;> rfl
    rw [H]
    exact ih r _
  | reveal i m hv fallback k ih =>
    rw [delayed,delayed,map_bind]
    apply bind_congr
    rintro (_|r)
    · rw [Functor.map_map]
    · exact ih r (m::l)
end Socket.Credential.MultiUser.Tree

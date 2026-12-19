-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyPaid

/-! Payment commutes with any common report, including genuine aborts. -/
namespace Socket.Credential.Screen
open OracleComp OracleSpec ENNReal
variable {A B : Type} (p : ProbComp A) (q : ProbComp (Option A)) (v : ℝ≥0∞)

theorem map (f : A → B) (ok : Paid p q v) :
    Paid (f <$> p) (Option.map f <$> q) v := by
  intro E miss
  rw [prEvent_map,prEvent_map]
  exact ok (fun o => E (o.map f)) miss

theorem transport {r : ProbComp A} (ok : Paid p q v) (law : p =ᵈ r) :
    Paid r q v := by
  intro E miss
  rw [ok E miss,law.prEvent_eq]

theorem priced_exact {C : Type} (book : Finset C) (trial : ProbComp (Option A))
    (law : trial =ᵈ p >>= priced book) :
    Paid p trial (price book) := by
  intro E miss
  exact (law.prEvent_eq E).trans (selected book p E miss)

end Socket.Credential.Screen

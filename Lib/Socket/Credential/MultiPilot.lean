-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiProgram
import Socket.Oracle

/-! A concrete policy regression. Two successful enrollments, one failed
enrollment and an interleaved direct issue. The already occupied response
decides which holder is revealed. A second request returns that cached
credential, and the same logical cell is read again. -/
namespace Socket.Credential.MultiUser.Pilot
open OracleComp OracleSpec
abbrev Cell := Cache Unit (Fin 2)
abbrev Reading := Fin 2 × Cell
abbrev Outcome := Option ((Fin 2) × ℕ × ℕ × Reading)
abbrev Visit (a : Fin 3 → Option ℕ) := Tree 3 ℕ ℕ Cell Reading Outcome a

def read (t : Cell) : ProbComp Reading := (roStep ()).run t
def occupied (b : Fin 2) : Cell := fun _ => some b

def sign (m : ℕ) : ProbComp (Option ℕ) := pure (if m = 7 then none else some (10+m))

def script (t : Cell) : Visit (fun _ => none) :=
  .enroll 0 2 rfl
    (.issue 4 (fun _ =>
      .enroll 1 3 (by decide)
        (.enroll 2 7 (by decide) (.done none)
          (.show 0 2 (by decide) t fun y =>
            if y.1 = 0 then
              .reveal 0 2 (by decide) none (fun r =>
                .toss (read y.2) fun z => .done (some (y.1,r,r,z)))
            else
              .reveal 1 3 (by decide) none (fun r =>
                .toss (read y.2) fun z => .done (some (y.1,r,r,z)))))
        (.done none))) (.done none)

def finish (x : Outcome) (j : Journal 3 ℕ ℕ) : ProbComp (Outcome × List ℕ) :=
  pure (x,entitled j)

def visit (b : Fin 2) :=
  Tree.play sign (fun _ _ => read) finish (script (occupied b)) (fun _ => none) []

def expected (b : Fin 2) : Outcome × List ℕ :=
  (some (b,12+b.val,12+b.val,(b,occupied b)),[2+b.val,4])

theorem seen (b : Fin 2) : visit b = pure (expected b) := by
  fin_cases b <;> rfl

theorem limit (t : Cell) : (script t).budget 1 1 := by
  simp only [script,Tree.budget]
  refine ⟨⟨by decide,fun _ => ⟨⟨trivial,?_⟩,trivial⟩⟩,trivial⟩
  intro y
  split <;> simp [Tree.budget]

end Socket.Credential.MultiUser.Pilot

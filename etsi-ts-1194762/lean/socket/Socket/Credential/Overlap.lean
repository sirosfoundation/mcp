-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PublicWitness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-! # Regression checks for overlapping modules

A deliberately tiny arithmetic model with known generator relation.
This tests the deterministic interface and the meaning of its error
branch. It makes no security claim about a signature or commitment. -/

namespace Socket.Credential.Overlap

private abbrev Z := ZMod 11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def check (k d : Z) (m : Fin 5 → Z) (a : Z) : Prop :=
  a = k + d + m 0 + m 1 + m 2 + m 3 + m 4

private def I : Scheme Z 5 where
  Key := Z
  Public := Z
  Domain := Z
  Auth := Z
  Failure := Empty
  pk := id
  domain _ := 1
  verifies := check
  failed _ _ _ := False

private def row (j : Fin 5) : Z := (j.val : Z) + 3

private def V : Vector Z 5 I.Auth :=
  ⟨[(4,1), (6,2), (7,3)], row, (6 : Z)⟩

/-- Two ordered values with a constrained coordinate and an order-sensitive checksum. -/
private def predicate (p : Fin 2) (m : List Z) (w : Z) : Prop :=
  m.length = 2 ∧
  (if p = 0 then m[1]? = some 4 else m[0]? = some 6) ∧
  w = m.getD 0 0 + 2 * m.getD 1 0

private def moduleAt (p : Fin 2) : Meaning Z Z (List Z) where
  commits := id
  iss _ ms := ms.length = 2
  Wit := Z
  rel _ ops w := predicate p (ops.map Prod.fst) w
  Brk := Empty
  breaks _ _ := False

/-- Disclose 0, leave 2 unused, commit 1,3,4. The views select 4,1 and
3,4. Coordinate 4 is first in one view and last in the other. -/
private def X : Frame I Z Z Unit 2 where
  pg := ⟨1,3⟩
  enc := id
  admits m := m 0 = 3
  pkOf _ := (2 : Z)
  context _ := (1 : Z)
  commitments _ := [7,1,5]
  indices _ := [1,3,4]
  disclosed _ := [(0,3)]
  Statement _ := List Z
  statement p _ := (if p = 0 then [5,7] else [1,5] : List Z)
  meaning := moduleAt
  wire p _ := if p = 0 then [2,0] else [1,2]

private def R : X.PublicRelation where
  verify := check
  predicate p _ := predicate p

private def ops (mixed : Bool) (p : Fin 2) : List (Z × Z) :=
  if p = 0 then [(7,3),(4,1)]
  else if mixed then [(6,2),(4,4)] else [(6,2),(7,3)]

private def returns (mixed : Bool) : X.Results :=
  fun p => .inl (ops mixed p, (if p = 0 then 4 else if mixed then 3 else 9 : Z))

private theorem shape : X.SetLayout () := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  rw [List.disjoint_left]
  change ∀ ⦃j : Fin 5⦄, j ∈ [0] → j ∉ [1,3,4]
  decide

private theorem wired : X.Wired () := by
  intro p
  fin_cases p
  · change (∀ b ∈ [2,0], b < 3) ∧ _
    exact ⟨by decide, rfl⟩
  · change (∀ b ∈ [1,2], b < 3) ∧ _
    exact ⟨by decide, rfl⟩

private theorem core : X.CoreHolds (2 : Z) () (.inl V) := by
  refine ⟨.cons ?_ (.cons ?_ (.cons ?_ .nil)), rfl, ?_, ?_⟩
  · unfold Opens; decide
  · unfold Opens; decide
  · unfold Opens; decide
  · change ∀ a ∈ [((0,3) : Fin 5 × Z)], row a.1 = a.2
    simp [row]
  · change (6 : Z) = 2 + 1 + row 0 + row 1 + row 2 + row 3 + row 4
    decide

private theorem localChecks (mixed : Bool) : X.PluginsHold () (returns mixed) := by
  intro p
  cases mixed <;> fin_cases p <;> refine ⟨.cons ?_ (.cons ?_ .nil), fun _ => ?_⟩
  all_goals first | (unfold Opens; decide) |
    (change predicate _ _ _; unfold predicate; decide)

private theorem eq_of_zip {a c : Z × Z} {l : List (Z × Z)}
    (h : (a,c) ∈ l.zip l) : a = c := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h; rfl
    · exact ih h

/-- The nonidentity permutation and shared coordinate admit a single
public witness computed on the real local outputs. -/
theorem overlappingSuccess :
    ∃ u, X.assembleWitness () (.inl V) (returns false) = some u ∧
      X.ExactReturns () (.inl V) (returns false) u ∧ X.PublicHolds R () u := by
  have impl : X.Implements R (2 : Z) :=
    ⟨fun _ _ h => h, fun _ _ _ _ _ h => h⟩
  have bound : X.BoundTo (2 : Z) () := ⟨rfl,rfl⟩
  have dom : X.Domains () V.values := by intro p; fin_cases p <;> rfl
  rcases X.publicComposition R (2 : Z) () (.inl V) (returns false) impl bound wired shape core
      (localChecks false) (fun v eq _ => (Sum.inl.inj eq) ▸ dom) with ok | alt
  · exact ok
  rcases alt with ⟨_,bad,_⟩ | ⟨p,b,_⟩ | ⟨v,a,c,hv,conf⟩
  · cases bad
  · change Empty at b
    cases b
  · have eq := Sum.inl.inj hv
    subst v
    obtain ⟨p, l, w, out, z, _, _, _, _, diff, _⟩ := conf
    have same : ops false p = l := congrArg Prod.fst (Sum.inl.inj out)
    have proj : (X.wire p ()).map (fun b => V.ops.getD b (0,0)) = ops false p := by
      fin_cases p <;> rfl
    rw [proj, same] at z
    exact False.elim (diff (eq_of_zip z))

/-- The second module can open the same point 5 to (4,4) in this toy
group. Local checks still pass. The conflict is real and no single
assignment of openings can explain both returns. -/
theorem overlappingConflict :
    X.CoreHolds (2 : Z) () (.inl V) ∧ X.PluginsHold () (returns true) ∧
    X.MessageConflict () V (returns true) (4,4) (7,3) ∧
    ¬ ∃ u, X.ExactReturns () (.inl V) (returns true) u := by
  refine ⟨core, localChecks true, ?_, ?_⟩
  · apply (X.conflict_iff_messageConflict _ _ _ _ _ wired (by decide)).mp
    refine ⟨1, ops true 1, (3 : Z), rfl, ?_, 5, ?_, ?_, ?_, ?_⟩
    · decide
    · change (5 : Z) ∈ [1,5]
      decide
    · unfold Opens; decide
    · unfold Opens; decide
    · unfold PedRel; decide
  · rintro ⟨u, hu⟩
    have h₀ := congrArg (fun z => z.1[0]?) (Sum.inl.inj (hu.2.2 0))
    have h₁ := congrArg (fun z => z.1[1]?) (Sum.inl.inj (hu.2.2 1))
    change some ((7,3) : Z × Z) = some (u.core.values 4, u.blind 4) at h₀
    change some ((4,4) : Z × Z) = some (u.core.values 4, u.blind 4) at h₁
    exact (by decide : (7 : Z) ≠ 4) (congrArg Prod.fst (Option.some.inj (h₀.trans h₁.symm)))

end Socket.Credential.Overlap

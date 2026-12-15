-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PluginExtension
import Mathlib.Algebra.Field.ZMod

/-! # A one-slot addition using an existing commitment

An arithmetic fixture over ZMod 11. The old predicate reads wire [1].
The new one checks an ordered checksum on [0,1]. Signing and commitment
parameters here are deliberately insecure. The two possible openings
of point 5 also exercise the incremental rule's failure branch. -/

namespace Socket.Credential.ExtensionTest

private abbrev Z := ZMod 11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def I : Scheme Z 3 where
  Key := Z
  Public := Z
  Domain := Z
  Auth := Z
  Failure := Empty
  pk := id
  domain k := k + 1
  verifies k d m a := a = k + d + m 0 + 2 * m 1 + 3 * m 2
  failed _ _ _ := False

private def row (i : Fin 3) : Z := if i = 0 then 9 else if i = 1 then 4 else 7
private def V : Vector Z 3 I.Auth := ⟨[(4,1),(7,3)], row, (10 : Z)⟩

private def prior : Meaning Z Z Z where
  commits d := [d]
  iss _ ms := ms.length = 1
  Wit := Z
  rel _ ops w := ops.map Prod.fst = [w] ∧ w = 7
  Brk := Empty
  breaks _ b := b.elim

private def X : Frame I Z Z Z 1 where
  pg := ⟨1,3⟩
  enc := id
  admits m := m 1 = 4
  pkOf k := k
  context k := k + 1
  commitments _ := [7,5]
  indices _ := [1,2]
  disclosed _ := [(0,9)]
  Statement _ := Z
  statement _ _ := 5
  meaning _ := prior
  wire _ _ := [1]

private def r : X.Results := fun _ => .inl ([(7,3)], (7 : Z))

private def checksum : Meaning Z Z Z where
  commits _ := [7,5]
  iss _ ms := ms[0]? = some 4
  Wit := Z
  rel target ops w :=
    w = (ops.getD 0 (0,0)).1 + 2 * (ops.getD 1 (0,0)).1 ∧ w = target
  Brk := Empty
  breaks _ b := b.elim

private def A : Frame.Addition Z Z Z (Z × Z) where
  original := Prod.fst
  Stmt := Z
  statement := Prod.snd
  meaning := checksum
  wire _ := [0,1]

private def result (a : Z × Z) (t : Z) : A.meaning.Result :=
  .inl ([(4,1),a],t)

private theorem opens : List.Forall₂ (Opens X.pg) (X.commitments 2) V.ops := by
  refine .cons ?_ (.cons ?_ .nil) <;> unfold Opens <;> decide

private theorem authenticated : X.CoreHolds (2 : Z) 2 (.inl V) := by
  refine ⟨opens,rfl,?_,?_⟩
  · change ∀ a ∈ [((0,9) : Fin 3 × Z)], row a.1 = a.2
    simp [row]
  · change (10 : Z) = 2 + (2 + 1) + row 0 + 2 * row 1 + 3 * row 2
    decide

/-- A successful original with disclosure at signed position zero.
The existing predicate uses the opening of signed position two. -/
theorem prior_record : X.Returned (2 : Z) 2 (.inl V) r [row] := by
  refine ⟨V,row,rfl,?_,List.mem_cons_self,rfl,⟨?_,?_⟩,V,rfl,authenticated,
    rfl,?_,?_,?_⟩
  · simp [Frame.scan,V,X]
  · change ∀ a ∈ [((0,9) : Fin 3 × Z)], row a.1 = a.2
    simp [row]
  · intro p
    refine ⟨[(7,3)],(7 : Z),rfl,.cons ?_ .nil,rfl,rfl⟩
    change Opens X.pg (5 : Z) ((7,3) : Z × Z)
    unfold Opens
    decide
  · change (10 : Z) = 2 + (2 + 1) + row 0 + 2 * row 1 + 3 * row 2
    decide
  · intro p
    refine ⟨[(7,3)],(7 : Z),rfl,rfl,rfl,.cons ?_ .nil,fun _ => ⟨rfl,rfl⟩⟩
    change Opens X.pg (5 : Z) ((7,3) : Z × Z)
    unfold Opens
    decide
  · exact fun _ => ⟨[(7,3)],(7 : Z),rfl,rfl,rfl⟩

private theorem wired (t : Z) : A.Wiring X (2,t) := by
  change (∀ b ∈ [0,1], b < 2) ∧ _
  exact ⟨by decide,rfl⟩

private theorem apply_step (a : Z × Z) (t : Z)
    (test : A.meaning.Holds X.pg t (result a t)) :
    (A.extend X).Returned (2 : Z) (2,t) (.inl V) (A.insert X r (result a t)) [row] ∨
      A.Failure X (2,t) (.inl V) (result a t) := by
  refine A.step X (2 : Z) (2,t) (.inl V) r (result a t) [row] prior_record
    ⟨rfl,rfl⟩ (wired t) ?_ test
  intro M _ adm
  exact congrArg some (show M 1 = 4 from adm)

/-- Wiring, issuance and local checks for the enlarged frame reduce
to the one added component, even at the overlapping position. -/
theorem combined (a : Z × Z) (t : Z)
    (test : A.meaning.Holds X.pg t (result a t)) :
    (A.extend X).Wired (2,t) ∧
    (∀ M, X.admits M → (A.extend X).Linked M (2,t)) ∧
    (A.extend X).PluginsHold (2,t) (A.insert X r (result a t)) := by
  refine ⟨(A.wired X _).mpr ⟨?_,wired t⟩,fun M adm => (A.linked X _ M).mpr
    ⟨fun _ => rfl,congrArg some (show M 1 = 4 from adm)⟩,
    (A.checked X _ r _).mpr ⟨?_,test⟩⟩
  · intro p
    change (∀ b ∈ [1], b < 2) ∧ _
    exact ⟨by decide,rfl⟩
  · intro p
    refine ⟨.cons ?_ .nil,fun _ => ⟨rfl,rfl⟩⟩
    change Opens X.pg (5 : Z) ((7,3) : Z × Z)
    unfold Opens
    decide

private theorem same_zip {a c : Z × Z} {l : List (Z × Z)}
    (h : (a,c) ∈ l.zip l) : a = c := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h; rfl
    · exact ih h

/-- The extra slot uses position one of the commitment list, also
the old slot's only position. The original signed record survives. -/
theorem reuse :
    (A.extend X).Returned (2 : Z) (2,7) (.inl V) (A.insert X r (result (7,3) 7)) [row] := by
  have valid : A.meaning.Holds X.pg (7 : Z) (result (7,3) 7) := by
    refine ⟨opens, fun _ => ⟨?_,rfl⟩⟩
    change (7 : Z) = 4 + 2 * 7
    decide
  rcases apply_step (7,3) 7 valid with ok | ⟨b,_⟩ | ⟨v,a,c,hv,conf⟩
  · exact ok
  · change Empty at b
    cases b
  · cases Sum.inl.inj hv
    obtain ⟨_,u,x,eq,z,_,_,_,_,ne,_⟩ := conf
    cases Sum.inl.inj eq
    exact False.elim (ne (same_zip (l := V.ops) z))

/-- The other opening of the same point also passes its local check.
The mismatch is detected at the one reused slot and precludes a
joint returned witness, while the original result remains valid. -/
theorem different :
    A.meaning.Holds X.pg (1 : Z) (result (4,4) 1) ∧
    A.Failure X (2,1) (.inl V) (result (4,4) 1) ∧
    ¬ (A.extend X).Returned (2 : Z) (2,1) (.inl V) (A.insert X r (result (4,4) 1)) [row] := by
  have valid : A.meaning.Holds X.pg (1 : Z) (result (4,4) 1) := by
    refine ⟨.cons ?_ (.cons ?_ .nil), fun _ => ⟨?_,rfl⟩⟩
    · unfold Opens; decide
    · unfold Opens; decide
    · change (1 : Z) = 4 + 2 * 4
      decide
  have bad : ¬ (A.extend X).Returned (2 : Z) (2,1) (.inl V)
      (A.insert X r (result (4,4) 1)) [row] := by
    intro ok
    obtain ⟨_,a,u,x,t,y,_,_,hu,ht,f,g⟩ :=
      A.overlap X (2 : Z) (2,1) (.inl V) r (result (4,4) 1) [row] ok
        (wired 1) 0 1 0 1 rfl rfl
    cases Sum.inl.inj hu
    cases Sum.inl.inj ht
    exact (by decide : ((4,4) : Z × Z) ≠ (7,3)) (Option.some.inj (f.trans g.symm))
  exact ⟨valid,(apply_step (4,4) 1 valid).resolve_left bad,bad⟩

end Socket.Credential.ExtensionTest

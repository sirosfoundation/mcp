-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.PublicRecovery
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-! # A different authentication witness and permuted plugin openings

A finite sanity check only. The witness contains the public domain and
the signed vector itself, so there is no cryptographic security claim.
There are three coordinates, one disclosure, and two overlapping modules.
The first module uses the committed positions in reverse order. -/

namespace Socket.Credential.Example

abbrev K := ZMod 7
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev scheme : Scheme K 3 where
  Key := Bool
  Public := ℕ
  Domain := ℕ
  Auth := ℕ × (Fin 3 → K)
  Failure := Empty
  pk k := if k then 1 else 0
  domain pk := pk + 10
  verifies k d m a := d = (if k then 1 else 0) + 10 ∧ a = (d,m)
  failed _ _ e := nomatch e

def raw (i : Fin 3) : K := if i = 0 then 1 else if i = 1 then 2 else 3

def vec : Vector K 3 scheme.Auth where
  values := raw
  ops := [(2,1),(3,3)]
  witness := (11,raw)

def view (p : Fin 2) : List (K × K) :=
  if p = 0 then [(3,3),(2,1)] else [(2,1)]

def targets (p : Fin 2) : List K := if p = 0 then [3,2] else [2]

def check (p : Fin 2) : Meaning K K (List K) where
  commits s := s
  iss _ ms := ms = targets p
  Wit := List K
  rel _ ops w := ops.map Prod.fst = targets p ∧ w = targets p
  Brk := Empty
  breaks _ b := nomatch b

def frame : Frame scheme K K Unit 2 where
  pg := ⟨1,2⟩
  enc := id
  admits m := m 1 = 2 ∧ m 2 = 3
  pkOf _ := 1
  context _ := 11
  commitments _ := [4,2]
  indices _ := [1,2]
  disclosed _ := [(0,1)]
  Statement _ := List K
  statement p _ := if p = 0 then [2,4] else [4]
  meaning := check
  wire p _ := if p = 0 then [1,0] else [0]

def results : frame.Results := fun p => .inl (view p,targets p)
def e : scheme.Result := .inl vec

theorem wired : frame.Wired () := by
  intro p
  fin_cases p <;> decide

theorem linked (m) (a : frame.admits m) : frame.Linked m () := by
  intro p
  change m 1 = 2 ∧ m 2 = 3 at a
  fin_cases p <;> simp [frame, check, targets, a.1, a.2, List.filterMap]

theorem holds : frame.CoreHolds true () e := by
  refine ⟨.cons ?_ (.cons ?_ .nil), rfl, ?_, ?_⟩
  · change (4 : K) = (2 : K) • (1 : K) + (1 : K) • (2 : K)
    decide
  · change (2 : K) = (3 : K) • (1 : K) + (3 : K) • (2 : K)
    decide
  · intro a ha
    obtain rfl : a = (0,1) := List.mem_singleton.mp ha
    rfl
  · exact ⟨rfl,rfl⟩

theorem plugins : frame.PluginsHold () results := by
  intro p
  fin_cases p
  · refine ⟨.cons ?_ (.cons ?_ .nil), fun _ => ⟨rfl,rfl⟩⟩
    · change (2 : K) = (3 : K) • (1 : K) + (3 : K) • (2 : K)
      decide
    · change (4 : K) = (2 : K) • (1 : K) + (1 : K) • (2 : K)
      decide
  · refine ⟨.cons ?_ .nil, fun _ => ⟨rfl,rfl⟩⟩
    change (4 : K) = (2 : K) • (1 : K) + (1 : K) • (2 : K)
    decide

theorem noAlternative : ¬ frame.Alternative true () e results := by
  rintro (⟨b,_⟩ | ⟨p,b,_⟩ | ⟨v,a,c,hv,p,ops,w,hp,hmem,d,_,_,_,hne,_⟩)
  · exact Empty.elim b
  · exact Empty.elim b
  · have eq : vec = v := Sum.inl.inj hv
    subst v
    have same : (view p,targets p) = (ops,w) := Sum.inl.inj hp
    cases same
    apply hne
    fin_cases p <;> simp [view,frame,vec,List.zip] at hmem <;> grind

theorem matched : frame.Returned true () e results [raw] := by
  rcases frame.attribution true () e results [raw] (by
    intro m hm
    obtain rfl : m = raw := List.mem_singleton.mp hm
    exact ⟨rfl,rfl⟩) linked ⟨rfl,rfl⟩ wired holds plugins with ret | forgery | coll | alt
  · exact ret
  · obtain ⟨v,hv,_,fresh⟩ := forgery
    have eq : vec = v := Sum.inl.inj hv
    subst v
    exact (fresh (List.mem_singleton.mpr rfl)).elim
  · obtain ⟨_,_,_,_,ne,eq⟩ := coll
    exact (ne eq).elim
  · exact (noAlternative alt).elim

theorem fresh : frame.Forgery true [] e ∧ ¬ frame.Returned true () e results [] := by
  refine ⟨⟨vec,rfl,⟨rfl,rfl⟩,by simp⟩,?_⟩
  rintro ⟨_,_,_,_,hm,_⟩
  exact List.not_mem_nil hm

def publicRelation : frame.PublicRelation where
  verify pk d m a := d = pk + 10 ∧ a = (d,m)
  predicate p _ ms w := ms = targets p ∧ w = targets p

theorem publicReturn : frame.PublicReturn publicRelation () e results [raw] := by
  refine frame.publicOfReturned publicRelation true _ _ _ _ ?_ linked ⟨rfl,rfl⟩ wired ?_ matched
  · exact ⟨fun _ _ h => h,fun _ _ _ _ _ h => h⟩
  · refine ⟨by decide,by decide,?_,?_⟩
    · simp [frame]
    · intro p
      fin_cases p <;> decide

end Socket.Credential.Example

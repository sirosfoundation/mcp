-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Example
import Socket.Credential.Unforge

/-! # The finite example through the actual successful-issuance handler

Both kinds of refusal leave the log unchanged. A genuine offer yields the
very authentication witness used in the deterministic regression. This
example is deliberately forgeable and carries no hardness assumption. -/

open OracleComp OracleSpec Star

namespace Socket.Credential.Example

def issuer : Issuance scheme scheme.Auth Unit where
  keyGen := pure true
  sign k d m := if d = scheme.domain (scheme.pk k) ∧ m 0 = 1 then some ((d,m),()) else none

def refused (i : Fin 3) : K := if i = 0 then 0 else raw i

theorem issued : issuer.Issued frame.enc frame.admits true raw :=
  ⟨⟨rfl,rfl⟩,(vec.witness,()),by decide⟩

theorem admitted_refusal :
    frame.admits refused ∧ ¬ issuer.Issued frame.enc frame.admits true refused := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  rintro ⟨_,u,eq⟩
  have none : issuer.sign true (scheme.domain (scheme.pk true)) (frame.enc ∘ refused) = none := by decide
  rw [none] at eq
  contradiction

abbrev Transcript := Phase1Spec (Fin 3) (Fin 8) Unit scheme.Auth K 3

def ask (m : Fin 3 → K) : OracleComp Transcript (Option (scheme.Auth × Unit)) :=
  liftM (Transcript.query (.inr m))

def prefixRun : OracleComp Transcript (Option (scheme.Auth × Unit)) := do
  let _ ← ask (fun _ => 0)
  let _ ← ask refused
  ask raw

theorem prefix_exact :
    (simulateQ (phase1Impl (issuer.offer frame.enc frame.admits true)) prefixRun).run
        ((fun _ => none), []) =
      pure (some (vec.witness,()),((fun _ => none),[raw])) := by
  classical
  have good : issuer.offer frame.enc frame.admits true raw = some (vec.witness,()) := by
    rw [Issuance.offer,ite_eq_left issued.1]
    decide
  have denied : issuer.offer frame.enc frame.admits true refused = none := by
    rw [Issuance.offer,ite_eq_left admitted_refusal.1]
    decide
  have bad : issuer.offer frame.enc frame.admits true (fun _ => 0) = none := by
    rw [Issuance.offer,ite_eq_right]
    change ¬ ((0 : K) = 2 ∧ (0 : K) = 3)
    decide
  simp only [prefixRun,ask,simulateQ_bind,simulateQ_spec_query,phase1Impl,
    StateT.run,bad,denied,good]
  rfl

def setting : StarSetting 3 (fun _ => Unit) (fun _ => Fin 8) (fun _ => Unit)
    (Fin 3) (Fin 8) Unit where
  fs _ := ⟨fun _ _ => true, fun _ _ => (), fun _ proof => proof⟩
  stmt _ _ := ()
  proof _ _ := 0
  hashIn i _ _ := i
  hashIn_inj _ _ _ _ _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  ok _ := true

def pair : Pair (P := 2) scheme K K setting where
  frame := frame
  slots _ := slot1 id 1
  core _ _ := e
  plugin p _ _ := results p

theorem sound : pair.Sound := by
  refine ⟨fun _ _ => rfl,fun _ _ => wired,?_,fun p _ _ _ _ => plugins p,?_⟩
  · intro k o π _ eq _
    cases k
    · contradiction
    · exact holds
  · exact fun m h _ _ => linked m h

def binds (_ : Fin 3) (_ : Unit) (n : Fin 2) : Prop := n = 0

def sibling : (i : Fin 3) → Fin 8 := fun _ => 1

theorem recordedOutcome :
    pair.Candidate binds (fun _ => True) true 0 (some ((),sibling)) ∧
    pair.HasRecord true [raw] (some ((),sibling)) ∧
    ¬ pair.Miss binds (true,[raw],0,some ((),sibling)) := by
  have h : pair.HasRecord true [raw] (some ((),sibling)) := ⟨(),sibling,rfl,matched⟩
  refine ⟨⟨(),sibling,rfl,rfl,⟨rfl,fun _ => rfl,trivial⟩,?_⟩,h,fun miss => miss.2 h⟩
  intro i
  exact ⟨⟨rfl,rfl,rfl,show (0 : Fin 8) ≠ 1 by decide⟩,rfl⟩

theorem freshOutcome :
    pair.Miss binds (true,[],0,some ((),sibling)) ∧
    Pair.IsForgery scheme true (pair.authOut (some ((),sibling))) [] := by
  refine ⟨⟨recordedOutcome.1,?_⟩,raw,vec.witness,rfl,⟨rfl,rfl⟩,by simp⟩
  rintro ⟨o,π,h,yes⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact fresh.2 yes

end Socket.Credential.Example

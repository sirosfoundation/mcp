-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.PresentationForgery

/-! # Typed disclosures for the full-log presentation game

A successful issuer reply records the original vector of attributes. Each
schema position has its own attribute type and encoder. A discrepancy between
the raw and scalar success events yields two concrete unequal attributes at
one disclosed position of a successfully issued credential, with equal
encodings at that position. The range equations remain predicates on the
encoded signed scalars, as in the AGM verifier.
-/

namespace Agm.Bbs
open OracleComp OracleSpec ENNReal

variable {F G CtxB CtxR Out : Type} {L k : Nat}
variable {Raw : Fin L → Type}

structure RawIssueAttempt (Raw : Fin L → Type) (F : Type) where
  values : (j : Fin L) → Raw j
  reply : Option F

def encodeVector (enc : (j : Fin L) → Raw j → F) (v : (j : Fin L) → Raw j) : List F :=
  List.ofFn fun j => enc j (v j)

def rawSignedVectors (h : List (RawIssueAttempt Raw F)) : List ((j : Fin L) → Raw j) :=
  h.filterMap fun a => a.reply.map fun _ => a.values

def encodeAttempts (enc : (j : Fin L) → Raw j → F) (h : List (RawIssueAttempt Raw F)) :
    List (IssueAttempt F) := h.map fun a => ⟨encodeVector enc a.values, a.reply⟩

theorem signedVectors_encodeAttempts (enc : (j : Fin L) → Raw j → F) (h : List (RawIssueAttempt Raw F)) :
    signedVectors (encodeAttempts enc h) = (rawSignedVectors h).map (encodeVector enc) := by
  induction h with
  | nil => rfl
  | cons a rest ih =>
    cases hs : a.reply <;>
      simpa [signedVectors, successfulIssuances, encodeAttempts, rawSignedVectors, hs] using ih

variable [Field F] [AddCommGroup G] [Module F G]
variable (ao : AnnexOut F G CtxB CtxR Out k) (wire : Fin k → Out → Nat)
variable (enc : (j : Fin L) → Raw j → F)
variable (publicValue : Out → (j : Fin L) → Option (Raw j))

def RawPresentationSat (v : (j : Fin L) → Raw j) (o : Out) : Prop :=
  PresentationSat ao wire (encodeVector enc v) o ∧
    ∀ j a, publicValue o j = some a → v j = a

/-- The collision witness belongs to a successful issuance and a disclosure
in the original presentation, at the same schema position. -/
def DisclosedEncodingCollision (h : List (RawIssueAttempt Raw F)) (o : Out) : Prop :=
  ∃ v ∈ rawSignedVectors h, ∃ j a, publicValue o j = some a ∧ v j ≠ a ∧ enc j (v j) = enc j a

def RawPresentationWin (schema : PresentationSchema F L) (gv : Nat → G) (accepted : Bool)
    (o : Out) (h : List (RawIssueAttempt Raw F)) : Prop :=
  accepted = true ∧ UsesIssuer schema gv (ao.stmtB o) ∧
    (∀ i, RangeWired (ao.stmtB o) (ao.stmtR i o) (wire i o)) ∧
    ¬ ∃ v ∈ rawSignedVectors h, RawPresentationSat ao wire enc publicValue v o

/-- Pointwise reduction with no assumption that encodings are injective. -/
theorem rawPresentationWin_cases (schema : PresentationSchema F L) (gv : Nat → G)
    (accepted : Bool) (o : Out) (h : List (RawIssueAttempt Raw F))
    (visible : ∀ j a, publicValue o j = some a →
      (ao.stmtB o).disclosed.getD j.val none = some (enc j a))
    (win : RawPresentationWin ao wire enc publicValue schema gv accepted o h) :
    PresentationWin schema gv ao wire accepted o (encodeAttempts enc h) ∨
      DisclosedEncodingCollision enc publicValue h o := by
  classical
  obtain ⟨ha, hi, hw, hraw⟩ := win
  by_cases hs : ∃ m ∈ signedVectors (encodeAttempts enc h), PresentationSat ao wire m o
  · right
    obtain ⟨m, hm, sat⟩ := hs
    rw [signedVectors_encodeAttempts] at hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have hne : ¬ ∀ j a, publicValue o j = some a → v j = a :=
      fun agree => hraw ⟨v, hv, sat, agree⟩
    push Not at hne
    obtain ⟨j, a, hpublic, hdiff⟩ := hne
    refine ⟨v, hv, j, a, hpublic, hdiff, ?_⟩
    have scalar := sat.1 j.val (enc j a) (visible j a hpublic)
    simpa [encodeVector, List.getD, j.isLt] using scalar
  · exact Or.inl ⟨ha, hi, hw, hs⟩

abbrev AttributePair (Raw : Fin L → Type) := (j : Fin L) × Raw j × Raw j

/-- Inspect successful raw requests and the disclosed fields of the output.
The search returns the actual position and the two attributes. -/
def findDisclosedCollision [DecidableEq F] [∀ j, DecidableEq (Raw j)] (h : List (RawIssueAttempt Raw F)) (o : Out) :
    Option (AttributePair Raw) :=
  (rawSignedVectors h).findSome? fun (v : (j : Fin L) → Raw j) =>
    (List.finRange L).findSome? fun j => do
      let a ← publicValue o j
      if v j ≠ a ∧ enc j (v j) = enc j a then some ⟨j, v j, a⟩ else none

omit [Field F] in
theorem findDisclosedCollision_isSome [DecidableEq F] [∀ j, DecidableEq (Raw j)] (h : List (RawIssueAttempt Raw F)) (o : Out) :
    (findDisclosedCollision enc publicValue h o).isSome ↔ DisclosedEncodingCollision enc publicValue h o := by
  simp only [findDisclosedCollision, List.findSome?_isSome_iff, List.mem_finRange, true_and,
    DisclosedEncodingCollision]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  apply exists_congr
  intro j
  cases hp : publicValue o j with
  | none => simp
  | some a =>
    by_cases hmatch : v j ≠ a ∧ enc j (v j) = enc j a <;> simp [hmatch]

omit [Field F] in
theorem findDisclosedCollision_sound [DecidableEq F] [∀ j, DecidableEq (Raw j)]
    (h : List (RawIssueAttempt Raw F)) (o : Out) (pair : AttributePair Raw)
    (found : findDisclosedCollision enc publicValue h o = some pair) :
    pair.2.1 ≠ pair.2.2 ∧ enc pair.1 pair.2.1 = enc pair.1 pair.2.2 ∧
      publicValue o pair.1 = some pair.2.2 ∧
      ∃ v ∈ rawSignedVectors h, v pair.1 = pair.2.1 := by
  obtain ⟨v, hv, hrow⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some hrow
  cases hp : publicValue o j with
  | none => simp [hp] at hj
  | some a =>
    by_cases test : v j ≠ a ∧ enc j (v j) = enc j a
    · simp [hp, test] at hj
      subst pair
      exact ⟨test.1, test.2, hp, v, hv, rfl⟩
    · simp [hp, test] at hj

/-- The two bounds concern the very same execution of the raw issuer client.
Evaluating the collision test uses only public disclosures and its own raw
issuance queries and replies. The signature-hash replacement is independent. -/
theorem rawPresentation_loss [DecidableEq F] [∀ j, DecidableEq (Raw j)] {S : Type} (trial : ProbComp S)
    (schema : PresentationSchema F L) (gv : S → Nat → G) (accepted : S → Bool)
    (out : S → Out) (history : S → List (RawIssueAttempt Raw F))
    (visible : ∀ s ∈ support trial, ∀ j a, publicValue (out s) j = some a →
      (ao.stmtB (out s)).disclosed.getD j.val none = some (enc j a)) :
    Pr{let s ← trial}[RawPresentationWin ao wire enc publicValue schema (gv s) (accepted s) (out s) (history s)] ≤
      Pr{let s ← trial}[PresentationWin schema (gv s) ao wire (accepted s) (out s) (encodeAttempts enc (history s))] +
      Pr{let s ← trial}[(findDisclosedCollision enc publicValue (history s) (out s)).isSome] := by
  refine (prEvent_mono_of_support trial _ _ ?_).trans (prEvent_or_le trial _ _)
  intro s hs hw
  exact (rawPresentationWin_cases ao wire enc publicValue schema (gv s) (accepted s) (out s) (history s)
    (visible s hs) hw).imp id ((findDisclosedCollision_isSome enc publicValue (history s) (out s)).mpr)

end Agm.Bbs

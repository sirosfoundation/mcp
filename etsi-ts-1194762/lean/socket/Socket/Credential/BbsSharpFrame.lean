-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.BbsSharpOne
import Socket.Credential.IndexedComposition

/-!
One fixed keyed BBS# statement in the generic credential composition frame.
The abstract predicate consumes the same commitment and the same opening.
The issuer key is based at issuerBase. The holder equations retain s.g.
The issuer's secret key is used only by the scoring relation.
-/

namespace Socket.Credential.BbsSharp

variable {F G Nonce : Type} [Field F] [AddCommGroup G] [Module F G]
  (s : Statement F G Nonce) (issuerBase : G)

def keyedScheme : Scheme F 1 where
  Key := F
  Public := G
  Domain := Unit
  Auth := G × F × G
  Failure := Empty
  pk x := x • issuerBase
  domain _ := ()
  verifies x _ m a :=
    (x + a.2.1) • a.1 = s.g0 + a.2.2 + m 0 • s.g1 ∧ a.1 ≠ 0
  failed _ _ e := Empty.elim e

def predicateMeaning (pred : F → Prop) : Meaning F G G where
  commits C := [C]
  iss _ _ := True
  Wit := Unit
  rel _ ops _ := ∃ m rho, ops = [(m,rho)] ∧ pred m
  Brk := Empty
  breaks _ e := Empty.elim e

def fixedFrame (pred : F → Prop) : Frame (keyedScheme s issuerBase) G F Unit 1 where
  pg := s.pg
  enc := id
  admits _ := True
  pkOf _ := s.issuerPublic
  context _ := ()
  commitments _ := [s.C]
  indices _ := [0]
  disclosed _ := []
  Statement _ := G
  statement _ _ := s.C
  meaning _ := predicateMeaning pred
  wire _ _ := [0]

def coreReturn (w : Fin 6 → F) : (keyedScheme s issuerBase).Result :=
  .inl ⟨[(message w, opening w)], fun _ => message w,
    (recoveredCredential s w, issuerExponent w, holderPoint s w)⟩

def predicateReturn (pred : F → Prop) (w : Fin 6 → F) : (fixedFrame s issuerBase pred).Results :=
  fun _ => .inl ([(message w, opening w)], ())

theorem core_holds [DecidableEq G] (pred : F → Prop) (x : F) (a b : Proof F)
    (h : (compact s).TranscriptPair s a b)
    (issuer : s.B = x • s.A)
    (r1_nonzero : (read a b) 1 ≠ 0)
    (r3_nonzero : (read a b) 2 ≠ 0) :
    (fixedFrame s issuerBase pred).CoreHolds x () (coreReturn s issuerBase (read a b)) := by
  unfold Frame.CoreHolds coreReturn
  refine ⟨?_, ?_, by simp [fixedFrame], ?_⟩
  · simpa [fixedFrame, ValidOpening] using extracted_opening s a b h
  · simp [fixedFrame]
  · exact ⟨keyed_credential s x a b h issuer r1_nonzero,
      credential_nonzero s a b h r1_nonzero r3_nonzero⟩

theorem predicate_holds [DecidableEq G] (a b : Proof F)
    (h : (compact s).TranscriptPair s a b)
    (pred : F → Prop) (satisfies : pred (message (read a b))) :
    (fixedFrame s issuerBase pred).PluginsHold () (predicateReturn s issuerBase pred (read a b)) := by
  intro p
  unfold predicateReturn Meaning.Holds
  constructor
  · simpa [fixedFrame, predicateMeaning, ValidOpening] using extracted_opening s a b h
  · intro _
    exact ⟨message (read a b),opening (read a b),rfl,satisfies⟩

/-- The generic frame receives the actual keyed credential witness, one
opening and the unchanged abstract predicate return. Every other outcome is
an explicitly checked alternative of the existing composition contract. -/
theorem one_predicate [DecidableEq G] (x : F) (a b : Proof F)
    (h : (compact s).TranscriptPair s a b)
    (issuer : s.B = x • s.A)
    (r1_nonzero : (read a b) 1 ≠ 0)
    (r3_nonzero : (read a b) 2 ≠ 0)
    (key : s.issuerPublic = x • issuerBase)
    (pred : F → Prop) (satisfies : pred (message (read a b))) :
    (∃ v, coreReturn s issuerBase (read a b) = .inl v ∧
      (fixedFrame s issuerBase pred).JointWitness x () v
        (predicateReturn s issuerBase pred (read a b))) ∨
    (fixedFrame s issuerBase pred).Alternative x () (coreReturn s issuerBase (read a b))
      (predicateReturn s issuerBase pred (read a b)) := by
  let X := fixedFrame s issuerBase pred
  apply X.indexedConditional x () (coreReturn s issuerBase (read a b))
    (predicateReturn s issuerBase pred (read a b))
  · exact ⟨key, rfl⟩
  · intro p
    constructor
    · change ∀ b ∈ ([0] : List Nat), b < ([s.C] : List G).length
      simp
    · change [s.C] = [([s.C] : List G)[0]?.getD 0]
      simp
  · change ([0] : List (Fin 1)).Nodup
    simp
  · exact core_holds s issuerBase pred x a b h issuer r1_nonzero r3_nonzero
  · exact predicate_holds s issuerBase a b h pred satisfies
  · intro v _ _ p
    trivial

/-- In this single-slot experiment both readers return the same opening, so
the successful joint witness follows without invoking an error alternative. -/
theorem one_predicate_success [DecidableEq G] (x : F) (a b : Proof F)
    (h : (compact s).TranscriptPair s a b)
    (issuer : s.B = x • s.A)
    (r1_nonzero : (read a b) 1 ≠ 0)
    (r3_nonzero : (read a b) 2 ≠ 0)
    (key : s.issuerPublic = x • issuerBase)
    (pred : F → Prop) (satisfies : pred (message (read a b))) :
    ∃ v, coreReturn s issuerBase (read a b) = .inl v ∧
      (fixedFrame s issuerBase pred).JointWitness x () v
        (predicateReturn s issuerBase pred (read a b)) := by
  let w := read a b
  let X := fixedFrame s issuerBase pred
  let v : Vector F 1 (keyedScheme s issuerBase).Auth :=
    ⟨[(message w, opening w)], fun _ => message w,
      (recoveredCredential s w, issuerExponent w, holderPoint s w)⟩
  have core : X.CoreHolds x () (.inl v) := by
    simpa [X, coreReturn, v] using core_holds s issuerBase pred x a b h issuer r1_nonzero r3_nonzero
  have wired : X.Wired () := by
    intro p
    constructor
    · change ∀ b ∈ ([0] : List Nat), b < ([s.C] : List G).length
      simp
    · change [s.C] = [([s.C] : List G)[0]?.getD 0]
      simp
  have aligned : X.Aligned () v (predicateReturn s issuerBase pred w) := by
    intro p
    refine ⟨[(message w, opening w)], (), rfl, ?_, ?_, ?_, ?_⟩
    · change [(message w, opening w)] =
        ([0] : List Nat).map (fun b => v.ops.getD b (0,0))
      simp [v]
    · change [some (message w)] = [some (v.values 0)]
      rfl
    · simpa [X, fixedFrame, predicateMeaning, ValidOpening, v]
        using extracted_opening s a b h
    · intro _
      exact ⟨message w, opening w, rfl, satisfies⟩
  have domains : X.Domains () v.values := by
    intro p
    trivial
  refine ⟨v, rfl, ?_⟩
  exact X.joint_of_aligned x () v (predicateReturn s issuerBase pred w)
    ⟨key, rfl⟩ wired (by simp [X, fixedFrame]) core aligned domains

section Example

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def toyPredicate (m : F11) : Prop := m = 4

theorem example_joint :
    ∃ v, coreReturn toy toy.g
        (read (honestProof toyWitness toyMask 0) (honestProof toyWitness toyMask 1)) = .inl v ∧
      (fixedFrame toy toy.g toyPredicate).JointWitness (2 : F11) () v
        (predicateReturn toy toy.g toyPredicate
          (read (honestProof toyWitness toyMask 0) (honestProof toyWitness toyMask 1))) := by
  apply one_predicate_success toy toy.g 2 _ _ example_pair
  · decide
  · norm_num [read, honestProof, toyWitness, toyMask]
    decide
  · norm_num [read, honestProof, toyWitness, toyMask]
    decide
  · decide
  · norm_num [toyPredicate, message, read, honestProof, toyWitness, toyMask]
    decide

end Example

end Socket.Credential.BbsSharp

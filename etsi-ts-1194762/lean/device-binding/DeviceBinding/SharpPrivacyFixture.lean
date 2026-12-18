-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacySampled
import DeviceBinding.SharpHonestFamily

/-! Two eligible plans carrying distinct inputs at every issuer draw.
Keep the existing public fixture and explicitly extend its second
admission branch to the holder point 2 g. All generators are deliberately
related, so this is a functional test only. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Honest (Trial Table)
open Honest.Online (Plan Registration)
open Sampled

namespace PairTest

variable (b : Fixture.Basis)

local notation "Base" => Honest.Online.Example.registration b
local notation "Orig" => Fixture.sharp b

/-- The existing example forces the unique scalar one away from the
original issuer. Distinct holders there require a different policy. -/
theorem original_restricts (s : Scope) (i : Inputs ℕ) (k : BLSScalarˣ) (ne : k ≠ 1)
    (ok : good s Base i ((Base).parameters k)) :
    let p := (Base).parameters k
    i.point p = b.g ∧ i.holder p = 1 := by
  let p := (Base).parameters k
  have different : p.issuer ≠ (Orig).issuer := by
    rw [← (Honest.Online.Example.at_one b).1]
    exact fun e => ne ((Base).changed_issuer e)
  have policy : (Base).policy p =
      {Honest.fixturePolicy with admits := fun m pk => decide (m ≤ 2 ∧ pk = b.g)} :=
    ite_eq_right different
  obtain ⟨_,admissible⟩ := ok
  have yes : ((Base).policy p).admits (i.raw p) (i.point p) = true := admissible.admits
  rw [policy] at yes
  have point : i.point p = b.g := (of_decide_eq_true yes).2
  have holder : i.holder p • b.g = i.point p := admissible.point.symm
  exact ⟨point,b.cyclic.injective (holder.trans (point.trans (one_smul _ _).symm))⟩

def policy (p : Parameters) : Honest.Policy ℕ :=
  if p.issuer = (Orig).issuer then Honest.fixturePolicy
  else {Honest.fixturePolicy with
    admits := fun m pk => decide (m ≤ 2 ∧ (pk = b.g ∨ pk = (2 : BLSScalar) • b.g))}

def registration : Registration ℕ := {Base with policy := policy b}

local notation "Reg" => registration b

theorem same_parameters (k : BLSScalarˣ) :
    (Reg).parameters k = (Base).parameters k := rfl

theorem unchanged_at_one :
    (Reg).parameters 1 = Orig ∧ (Reg).policy ((Reg).parameters 1) = Honest.fixturePolicy := by
  have eq := (Honest.Online.Example.at_one b).1
  rw [same_parameters,eq]
  exact ⟨rfl,ite_eq_left rfl⟩

theorem admission (p : Parameters) (m : ℕ) (pk : BlsG1) :
    ((Reg).policy p).admits m pk = true ↔
      ((Base).policy p).admits m pk = true ∨
        (p.issuer ≠ (Orig).issuer ∧ m ≤ 2 ∧ pk = (2 : BLSScalar) • b.g) := by
  by_cases h : p.issuer = (Orig).issuer
  · have one : (Reg).policy p = Honest.fixturePolicy := ite_eq_left h
    have old : (Base).policy p = Honest.fixturePolicy := ite_eq_left h
    simp only [one,old,h,ne_eq,not_true_eq_false,false_and,or_false]
  · have two : (Reg).policy p = {Honest.fixturePolicy with
        admits := fun u y => decide (u ≤ 2 ∧ (y = b.g ∨ y = (2 : BLSScalar) • b.g))} :=
      ite_eq_right h
    have old : (Base).policy p = {Honest.fixturePolicy with
        admits := fun u y => decide (u ≤ 2 ∧ y = b.g)} := ite_eq_right h
    rw [two,old,and_iff_right h]
    simp only [decide_eq_true_eq,and_or_left]

def first : Inputs ℕ := ⟨fun _ => 1,fun _ => b.g,fun _ => 1⟩
def second : Inputs ℕ := ⟨fun _ => 2,fun _ => (2 : BLSScalar) • b.g,fun _ => 2⟩

theorem distinct (p : Parameters) :
    (first b).raw p ≠ (second b).raw p ∧ (first b).holder p ≠ (second b).holder p ∧
      (first b).point p ≠ (second b).point p := by
  have ne : (1 : BLSScalar) ≠ 2 := by decide
  refine ⟨(by decide : (1 : ℕ) ≠ 2),ne,?_⟩
  intro e
  exact ne (b.cyclic.injective ((one_smul _ _).trans e))

theorem both (p : Parameters) (hp : (Reg).Installed p) :
    Honest.Admissible p Fixture.request ((Reg).policy p) 1 b.g 1 1 ∧
    Honest.Admissible p Fixture.request ((Reg).policy p) 2 ((2 : BLSScalar) • b.g) 2 2 := by
  obtain ⟨k,_,rfl⟩ := ((Reg).installed_iff p).mp hp
  let p := (Reg).parameters k
  have c : p.constantPoint = (2 : BLSScalar) • b.g ∨ p.constantPoint = (3 : BLSScalar) • b.g := by
    by_cases h : p.issuer = (Orig).issuer
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  have accept : ((Reg).policy p).admits 1 b.g = true ∧
      ((Reg).policy p).admits 2 ((2 : BLSScalar) • b.g) = true ∧
      ((Reg).policy p).encode = Honest.fixturePolicy.encode := by
    change (policy b p).admits _ _ = _ ∧ (policy b p).admits _ _ = _ ∧
      (policy b p).encode = _
    unfold policy
    split
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨decide_eq_true ⟨by decide,.inl rfl⟩,decide_eq_true ⟨by decide,.inr rfl⟩,rfl⟩
  have ae : ((Reg).policy p).encode 1 = some 1 := by rw [accept.2.2]; decide
  have be : ((Reg).policy p).encode 2 = some 2 := by rw [accept.2.2]; decide
  refine ⟨⟨accept.1,ae,one_ne_zero,(one_smul _ _).symm,?_,Nat.zero_le _,?_⟩,
    ⟨accept.2.1,be,by decide,rfl,?_,Nat.zero_le _,?_⟩⟩
  · change p.constantPoint + b.g +
      (1 : BLSScalar) • ((3 : BLSScalar) • b.g) ≠ 0
    rcases c with h | h <;> rw [h]
    · refine ne_of_eq_of_ne ?_ (smul_ne_zero (by decide : (6 : BLSScalar) ≠ 0) b.nz)
      module
    · refine ne_of_eq_of_ne ?_ (smul_ne_zero (by decide : (7 : BLSScalar) ≠ 0) b.nz)
      module
  · exact (by decide : (1 : BLSScalar).val ≤ 3)
  · change p.constantPoint + (2 : BLSScalar) • b.g +
      (2 : BLSScalar) • ((3 : BLSScalar) • b.g) ≠ 0
    rcases c with h | h <;> rw [h]
    · refine ne_of_eq_of_ne ?_ (smul_ne_zero (by decide : (10 : BLSScalar) ≠ 0) b.nz)
      module
    · refine ne_of_eq_of_ne ?_ (smul_ne_zero (by decide : (11 : BLSScalar) ≠ 0) b.nz)
      module
  · exact (by decide : (2 : BLSScalar).val ≤ 3)

end PairTest

end DeviceBinding.SharpDate.Privacy

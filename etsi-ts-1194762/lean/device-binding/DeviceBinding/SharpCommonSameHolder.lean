-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyFixture
import DeviceBinding.SharpHonestCommonSampled

/-! One holder and two distinct signed DATE values on the original
two-holder registration. We retain its policy and its deliberately
related test generators. -/

namespace DeviceBinding.SharpDate.Honest.Online.SameHolder
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Privacy.Sampled (Inputs Scope good)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable (b : Fixture.Basis)
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b
local notation "D" => Fixture.request

def other : Inputs ℕ := ⟨fun _ => 2,fun _ => b.g,fun _ => 1⟩

theorem admissible (k : BLSScalarˣ) :
    let p := (R).parameters k
    Admissible p D ((R).policy p) 1 b.g 1 1 ∧ Admissible p D ((R).policy p) 2 b.g 1 2 := by
  let p := (R).parameters k
  obtain ⟨a,c⟩ := Privacy.PairTest.both b p ((R).installed k)
  refine ⟨a,?_,c.encode,a.holder,a.point,?_,c.lower,c.upper⟩
  · change (Privacy.PairTest.policy b p).admits 2 b.g = true
    unfold Privacy.PairTest.policy
    split
    · rfl
    · exact decide_eq_true ⟨by decide,.inl rfl⟩
  · change p.constantPoint + b.g + (2 : BLSScalar) • ((3 : BLSScalar) • b.g) ≠ 0
    by_cases h : p.issuer = (Fixture.sharp b).issuer
    · rw [show p.constantPoint = (2 : BLSScalar) • b.g from ite_eq_left h]
      refine ne_of_eq_of_ne ?_ (smul_ne_zero (by decide : (9 : BLSScalar) ≠ 0) b.nz)
      module
    · rw [show p.constantPoint = (3 : BLSScalar) • b.g from ite_eq_right h]
      refine ne_of_eq_of_ne ?_ (smul_ne_zero (by decide : (10 : BLSScalar) ≠ 0) b.nz)
      module

theorem admitted (s : Scope) (hs : ∀ p, s.range p = D)
    (p : Parameters) (hp : (R).Installed p) :
    good s R I p ∧ good s R (other b) p := by
  obtain ⟨k,_,rfl⟩ := ((R).installed_iff p).mp hp
  let p := (R).parameters k
  refine ⟨⟨1,?_⟩,⟨2,?_⟩⟩
  · change Admissible p (s.range p) ((R).policy p) 1 b.g 1 1
    rw [hs]
    exact (admissible b k).1
  · change Admissible p (s.range p) ((R).policy p) 2 b.g 1 2
    rw [hs]
    exact (admissible b k).2

variable (k : BLSScalarˣ)
local notation "P" => Registration.parameters (R) k
local notation "L" => Registration.policy (R) (P)

theorem issued (e f : BLSScalar) {a c : Entry ℕ}
    (ha : issue (P) k (L) 1 b.g e = some a)
    (hc : issue (P) k (L) 2 b.g f = some c) :
    a.input = (b.g,1) ∧ c.input = (b.g,2) := by
  obtain ⟨l,r⟩ := admissible b k
  exact ⟨(ready_of_issue (P) D k (L) 1 b.g 1 1 ((R).setup k) l e ha).1,
    (ready_of_issue (P) D k (L) 2 b.g 1 2 ((R).setup k) r f hc).1⟩

end DeviceBinding.SharpDate.Honest.Online.SameHolder

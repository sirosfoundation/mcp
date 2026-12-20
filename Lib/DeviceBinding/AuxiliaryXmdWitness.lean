-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryTransferWitness

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd AuxiliaryTrials

def roleRemainder {limbs reps : Nat} (outside : ByteArray → BindingDigest)
    (w : World limbs reps) : Option SMRound → ByteArray → BindingDigest
  | none => AuxiliaryTransfer.joined (joinFirst outside (deviceFieldDST 2) w.2.2) w.1
  | some _ => AuxiliaryTransfer.joined (joinFirst outside (deviceFieldDST 1) w.2.1) w.1

def roleTable {limbs reps : Nat} (w : World limbs reps) : Option SMRound → SeedTable
  | none => w.2.1
  | some _ => w.2.2

def fillRole {limbs reps : Nat} (w : World limbs reps) : Option SMRound → SeedTable → World limbs reps
  | none, t => (w.1,t,w.2.2)
  | some _, t => (w.1,w.2.1,t)

def roleTest {C : Type} {limbs reps : Nat} (outside : ByteArray → BindingDigest)
    (F : World limbs reps → C) (score : C → Bool) (root : C → BindingDigest)
    (w : World limbs reps) (r : Option SMRound) : BindingDigest → Bool :=
  xmdTest (roleRemainder outside w r) (roleDST r) (fun t => F (fillRole w r t))
    score (fun a => roleInput r (root a)) (roleTable w r)

theorem roleTest_eq {C : Type} {limbs reps : Nat} (outside : ByteArray → BindingDigest)
    (F : World limbs reps → C) (score : C → Bool) (root : C → BindingDigest)
    (w : World limbs reps) (r : Option SMRound) :
    roleTest outside F score root w r =
      (match r with | none => linkTest outside F score root w | some i => paTest outside F score root w i) := by
  cases r <;> rfl

theorem fill_sha {limbs reps : Nat} (fits : limbs*reps ≤ 65536) (outside : ByteArray → BindingDigest)
    (w : World limbs reps) (r : Option SMRound) (t : SeedTable) :
    sha outside (fillRole w r t) = joinFirst (roleRemainder outside w r) (roleDST r) t := by
  cases r with
  | none => exact at_link fits outside _
  | some i => exact at_pa fits outside _

def derivedField (table : ByteArray → BindingDigest) (r : Option SMRound) (root : BindingDigest) :=
  fieldChallenge (toFieldWord (fixedExpand table (roleInput r root) (roleDST r)))

theorem projected_link {limbs reps bits : Nat} (profile : Profile) (fits : bits ≤ 256)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (d : BindingDigest) :
    fieldChallenge (projectedWords (limbs := limbs) (reps := reps) profile bits fits table shake d).link =
      derivedField table none d := rfl

theorem projected_pa {limbs reps bits : Nat} (fits : bits ≤ 256)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (d : BindingDigest) (i : SMRound) :
    paChallenge (projectedWords (limbs := limbs) (reps := reps) .separatePA bits fits table shake d) i =
      derivedField table (some i) d := rfl

/-- A returned XMD word leads to an accepted partner with the same first
block seed and a different actual reduced field challenge, recomputing
the dependent second block at the changed public table. -/
theorem role_partner_witness {C : Type} {limbs reps U : Nat} (indexFits : limbs*reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (F : World limbs reps → C)
    (score : C → Bool) (root : C → BindingDigest) (w : World limbs reps) (r : Option SMRound)
    (xs : Fin U → BindingDigest) (word : BindingDigest)
    (found : firstPassing (roleTest outside F score root w r) xs = some word) :
    let rem := roleRemainder outside w r
    let seed := fun a => rem (b0Key (roleInput r (root a)) (roleDST r))
    let changed := fillRole w r (Function.update (roleTable w r) (seed (F w)) word)
    score (F changed) = true ∧ seed (F changed) = seed (F w) ∧
      derivedField (sha outside changed) r (root (F changed)) ≠
        derivedField (sha outside w) r (root (F w)) := by
  intro rem seed changed
  have original : fillRole w r (roleTable w r) = w := by cases r <;> rfl
  have test := firstPassing_sound _ _ _ found
  simp only [roleTest,xmdTest,partnerTest,Bool.and_eq_true,decide_eq_true_eq,original] at test
  obtain ⟨⟨⟨_,accept⟩,same⟩,different⟩ := test
  refine ⟨accept,same,?_⟩
  have base : sha outside w = joinFirst rem (roleDST r) (roleTable w r) := by
    simpa only [original] using fill_sha indexFits outside w r (roleTable w r)
  unfold derivedField
  rw [base,show sha outside changed = _ from fill_sha indexFits outside w r _]
  exact (changed_iff_observed rem (roleDST r) (roleTable w r) word
    (roleInput r (root (F w))) (roleInput r (root (F changed))) same).mp different

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

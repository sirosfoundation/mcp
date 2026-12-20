-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryScheduledChecks

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryTrials

/-- Only the separate-PA profile needs independent field-challenge partners
for the scalar-multiplication rounds. Both profiles need the link partner. -/
def PARoles : Profile → Type
  | .sharedBit => Empty
  | .separatePA => SMRound

instance (profile : Profile) : Fintype (PARoles profile) := by
  cases profile <;> unfold PARoles <;> infer_instance

def scheduledRound : (p : Profile) → PARoles p → SMRound
  | .sharedBit, i => nomatch i
  | .separatePA, i => i

def paChoice : (p : Profile) → SMRound → Option (PARoles p)
  | .sharedBit, _ => none
  | .separatePA, i => some i

@[simp] theorem scheduledCard (p : Profile) :
    Fintype.card (PARoles p) = (match p with | .sharedBit => 0 | .separatePA => 128) := by
  cases p with
  | sharedBit => exact Fintype.card_empty
  | separatePA => exact Fintype.card_fin 128

def transferPick {A : Type} {n m bits T U : Nat} (fits : bits ≤ 256)
    (F : World n m → A) (score : A → Bool) (root : A → BindingDigest)
    (w : World n m) (draws : SearchCoins m T U) (j : Fin n) :=
  (firstPassing (transferTest fits F score root w j) draws.1).getD (fun _ => 0)

def fieldPick {A R : Type} {n m T U : Nat} (outside : ByteArray → BindingDigest)
    (rounds : R → SMRound) (F : World n m → A) (score : A → Bool) (root : A → BindingDigest)
    (w : World n m) (draws : SearchCoins m T U) (i : Option R) :=
  (firstPassing (roleTest outside F score root w (i.map rounds)) draws.2).getD 0

theorem on_returned {A : Type} {opt : Option A} (fallback : A) {P : A → Prop}
    (found : ∃ a, opt = some a ∧ P a) : P (opt.getD fallback) := by
  obtain ⟨a,rfl,good⟩ := found
  exact good

/-- From a successful schedule, the fallback used to define total lookup
functions cannot be mistaken for a returned candidate: each chosen value
comes from the actual first-passing search for its role. -/
theorem picked_returns {A R : Type} {n m bits T U : Nat} (fits : bits ≤ 256)
    (outside : ByteArray → BindingDigest) (rounds : R → SMRound)
    (F : World n m → A) (score : A → Bool) (root : A → BindingDigest)
    (w : World n m) (draws : SearchCoins m T U)
    (found : ¬searchMiss fits outside rounds F score root w draws) :
    (∀ j, firstPassing (transferTest fits F score root w j) draws.1 =
      some (transferPick fits F score root w draws j)) ∧
    (∀ i, firstPassing (roleTest outside F score root w (i.map rounds)) draws.2 =
      some (fieldPick outside rounds F score root w draws i)) := by
  constructor
  · intro j
    unfold transferPick
    cases h : firstPassing (transferTest fits F score root w j) draws.1 with
    | none => exact (found (Or.inl ⟨j,h⟩)).elim
    | some a => rfl
  · intro i
    have eq : fieldTest outside rounds F score root w i = roleTest outside F score root w (i.map rounds) := by
      cases i <;> rfl
    unfold fieldPick
    cases h : firstPassing (roleTest outside F score root w (i.map rounds)) draws.2 with
    | none => exact (found (Or.inr ⟨i,eq ▸ h⟩)).elim
    | some a => rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

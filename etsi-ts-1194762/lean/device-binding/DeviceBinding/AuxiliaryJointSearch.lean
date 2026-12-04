-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBoundedSearch

/-! Probability of bounded auxiliary search loss for the common physical
pair. The event retains the full signing log; candidate draws come after
the centre and are independent of it. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd

abbrev Family (limbs reps : Nat) (A B : Type) := World limbs reps → PhysicalReport A B

noncomputable def enriched {A B : Type} (limbs reps : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B)
    (log : SigningLog) : ProbComp (Family limbs reps A B × World limbs reps) := do
  let F ← signedOutputs outside secret shake (physicalReportClient P choose) log
  Prod.mk F <$> ($ᵗ (World limbs reps) : ProbComp _)

noncomputable def searchExperiment {A B : Type} {limbs reps : Nat}
    (source : ProbComp (Family limbs reps A B × World limbs reps)) (T U : Nat) := do
  let z ← source
  Prod.mk z <$> ($ᵗ (SearchCoins reps T U) : ProbComp _)

noncomputable def scarcityAllowance (limbs reps bits q roles ht hx : Nat) : ENNReal :=
  let nt := Fintype.card (TransferBlock reps)
  let nx := Fintype.card BindingDigest
  ((limbs*((q+1)*((2^(256-bits))^reps+ht))*nx+(1+roles)*((q+1)*(fieldFiberBound+hx))*nt : Nat) : ENNReal) / (nt*nx : Nat)

noncomputable def trialAllowance (limbs reps roles ht hx T U : Nat) : ENNReal :=
  limbs * searchTail (Fintype.card (TransferBlock reps)) ht T +
  (1+roles : Nat) * searchTail (Fintype.card BindingDigest) hx U

/-- An accepted original that runs out of candidate words pays one
scarcity loss and one finite-search tail, unconditionally over private
wallet and signer randomness and all three public SHA coordinates. -/
theorem signed_search_loss {A B R : Type} [Fintype R] (rounds : R → SMRound) {limbs reps bits : Nat}
    (fits : bits ≤ 256) (indexFits : limbs * reps ≤ 65536) (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A)
    (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) (log : SigningLog)
    (q₁ q₂ : Nat) (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q₁)
    (childBudget : ∀ a, PFunctor.FreeM.IsChargeBound (choose a).2 clientShaCharge q₂)
    (score : A × SigningLog → Bool) (root : A × SigningLog → BindingDigest) (ht hx T U : Nat) :
    let attempt := searchExperiment (enriched limbs reps outside secret shake P choose log) T U
    let scored := fun r : PhysicalReport A B => score r.1.1
    let selected := fun r : PhysicalReport A B => root r.1.1
    Pr{let z ← attempt}[scored (z.1.1 z.1.2) = true ∧
      searchMiss fits outside rounds z.1.1 scored selected z.1.2 z.2] ≤
      scarcityAllowance limbs reps bits (q₁+q₂) (Fintype.card R) ht hx +
      trialAllowance limbs reps (Fintype.card R) ht hx T U := by
  classical
  intro attempt scored selected
  let source := enriched limbs reps outside secret shake P choose log
  let rare := fun z : Family limbs reps A B × World limbs reps =>
    z.2 ∈ rareWorlds fits outside rounds z.1 scored selected ht hx
  have scarcity : Pr{let z ← source}[rare z] ≤ _ :=
    physical_rare_probability rounds fits indexFits outside secret shake P choose log q₁ q₂ budget childBudget score root ht hx
  apply le_trans _ (add_le_add scarcity (le_refl _))
  apply prEvent_bind_le_prEvent_add_of_support source _ rare
  rintro ⟨F,w⟩ _ regular
  rw [prEvent_map]
  by_cases ha : scored (F w) = true
  · have bound := regular_search_miss fits outside rounds F scored selected w ht hx T U ha regular
    simpa [ha, trialAllowance] using bound
  · simp [ha]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

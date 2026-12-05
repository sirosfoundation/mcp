-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryJointSearch

/-! Start from the physical two-pass event itself and subtract only the
chance that an accepted centre fails the finite auxiliary searches. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

noncomputable def publicPairReport {A B : Type} (limbs reps : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B)
    (log : SigningLog) : ProbComp (World limbs reps × PhysicalReport A B) := do
  let w ← $ᵗ World limbs reps
  let table := sha outside w
  let result ← (simulateQ (Signing.signingImpl p256XModOrder p256Generator
    (InnerDigestSigning.p256Representative ∘ table) secret) (physicalPair table shake P choose)).run log
  pure (w,result)

private theorem discardCoins {C Coins D : Type} [SampleableType Coins]
    (source : ProbComp C) (f : C → D) :
    (fun z : C × Coins => f z.1) <$> (do let c ← source; Prod.mk c <$> ($ᵗ Coins : ProbComp _)) =ᵈ f <$> source := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  apply _root_.EvalDistEq.bind_right
  intro c
  exact OracleComp.EvalDistEq.bind_const _ _

theorem trial_physical_law {A B : Type} (limbs reps : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B)
    (log : SigningLog) (T U : Nat) :
    (fun z => (z.1.2,z.1.1 z.1.2)) <$> searchExperiment (enriched limbs reps outside secret shake P choose log) T U =ᵈ
      publicPairReport limbs reps outside secret shake P choose log := by
  refine (discardCoins (Coins := SearchCoins reps T U) (enriched limbs reps outside secret shake P choose log) (fun z => (z.2,z.1 z.2))).trans ?_
  have h := physical_family_observation outside secret shake P choose log ($ᵗ World limbs reps)
  simpa only [enriched, publicPairReport, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using h

/-- The scored physical event may inspect the original, the physical replay,
the raw table coordinates and the entire signing history. Its success is
covered by the joint finite-search success plus the two explicit losses. -/
theorem physical_search_coverage {A B R : Type} [Fintype R] (rounds : R → SMRound) {limbs reps bits : Nat}
    (fits : bits ≤ 256) (indexFits : limbs * reps ≤ 65536) (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A)
    (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) (log : SigningLog)
    (q₁ q₂ : Nat) (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q₁)
    (childBudget : ∀ a, PFunctor.FreeM.IsChargeBound (choose a).2 clientShaCharge q₂)
    (score : A × SigningLog → Bool) (root : A × SigningLog → BindingDigest) (ht hx T U : Nat)
    (win : World limbs reps × PhysicalReport A B → Prop) (accepts : ∀ x, win x → score x.2.1.1 = true) :
    let attempt := searchExperiment (enriched limbs reps outside secret shake P choose log) T U
    let missed := fun z => searchMiss fits outside rounds z.1.1
      (fun r : PhysicalReport A B => score r.1.1) (fun r => root r.1.1) z.1.2 z.2
    Pr{let x ← publicPairReport limbs reps outside secret shake P choose log}[win x] ≤
      Pr{let z ← attempt}[win (z.1.2,z.1.1 z.1.2) ∧ ¬missed z] +
      (scarcityAllowance limbs reps bits (q₁+q₂) (Fintype.card R) ht hx +
       trialAllowance limbs reps (Fintype.card R) ht hx T U) := by
  classical
  intro attempt missed
  have law := (trial_physical_law limbs reps outside secret shake P choose log T U).prEvent_eq win
  rw [← law, prEvent_map]
  let hit := fun z => win (z.1.2,z.1.1 z.1.2) ∧ ¬missed z
  let bad := fun z => score (z.1.1 z.1.2).1.1 = true ∧ missed z
  apply (prEvent_mono attempt _ (fun z => hit z ∨ bad z) (fun z hw => ?_)).trans
  · exact (prEvent_or_le attempt hit bad).trans (add_le_add (le_refl _)
      (signed_search_loss rounds fits indexFits outside secret shake P choose log q₁ q₂ budget childBudget score root ht hx T U))
  · by_cases miss : missed z
    · exact Or.inr ⟨accepts _ hw, miss⟩
    · exact Or.inl ⟨hw,miss⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

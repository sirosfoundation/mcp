-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryPhysicalShaBudget

/-! Average the auxiliary counts over the actual two-pass signing experiment.
The enriched experiment keeps the counterfactual family for analysis. Its
observable projection is the physical pair and final signing log. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd
open scoped ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

noncomputable def rareWorlds {C R : Type} [Fintype R] {limbs reps bits : Nat}
    (fits : bits ≤ 256) (outside : ByteArray → BindingDigest) (rounds : R → SMRound)
    (F : World limbs reps → C) (score : C → Bool) (root : C → BindingDigest)
    (ht hx : Nat) : Finset (World limbs reps) := by
  classical
  exact (Finset.univ.biUnion fun j => Finset.univ.filter fun w : World limbs reps =>
      w.1 ∈ transferRare fits F score root w.2.1 w.2.2 j ht) ∪
    (Finset.univ.filter fun w : World limbs reps => w.2.1 ∈ linkRare outside F score root w.1 w.2.2 hx) ∪
    (Finset.univ.biUnion fun i => Finset.univ.filter fun w : World limbs reps =>
      w.2.2 ∈ paRare outside F score root w.1 w.2.1 (rounds i) hx)

abbrev PhysicalReport (A B : Type) := ((A × SigningLog) × (B × SigningLog)) × SigningLog

/-- The order of drawing the private family and the uniform public table
can be exchanged. Keep the public table and full physical report together. -/
theorem physical_family_observation {A B : Type} {limbs reps : Nat}
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B)
    (log : SigningLog) (draw : ProbComp (World limbs reps)) :
    (do let F ← signedOutputs outside secret shake (physicalReportClient P choose) log
        let w ← draw
        pure (w,F w)) =ᵈ
      (do let w ← draw
          let r ← (simulateQ (Signing.signingImpl p256XModOrder p256Generator
            (InnerDigestSigning.p256Representative ∘ sha outside w) secret)
            (physicalPair (sha outside w) shake P choose)).run log
          pure (w,r)) := by
  refine (OracleComp.EvalDistEq.bind_bind_swap _ draw _).trans ?_
  apply _root_.EvalDistEq.bind_right
  intro w
  have law := (physicalReport_law outside secret shake P choose log w).map (Prod.mk w)
  simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] using law

private theorem scale_probability {M N a b : Nat} (hm : 0 < M) (hn : 0 < N)
    (bound : N*a ≤ M*b) : (a : ENNReal) / M ≤ (b : ENNReal) / N := by
  have m : (0 : ℝ) < M := by exact_mod_cast hm
  have n : (0 : ℝ) < N := by exact_mod_cast hn
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  apply (div_le_div_iff₀ m n).mpr
  exact_mod_cast (show a*N ≤ b*M by simpa only [Nat.mul_comm] using bound)

/-- Probability that a scoring original lacks sufficiently many transfer,
link or designated PA partners. The client includes both physical passes;
score and selected address inspect the original response and its log.
The bound averages over the private wallet and signer as well as over all
three public SHA domains. Outside SHA and the original SHAKE table are fixed. -/
theorem physical_rare_probability {A B R : Type} [Fintype R] (rounds : R → SMRound)
    {limbs reps bits : Nat} (fits : bits ≤ 256) (indexFits : limbs * reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B)
    (log : SigningLog) (q₁ q₂ : Nat) (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q₁)
    (childBudget : ∀ a, PFunctor.FreeM.IsChargeBound (choose a).2 clientShaCharge q₂)
    (score : A × SigningLog → Bool) (root : A × SigningLog → BindingDigest) (ht hx : Nat) :
    let Nt := Fintype.card (TransferBlock reps)
    let Nx := Fintype.card BindingDigest
    let Bt := (q₁+q₂+1) * ((2^(256-bits))^reps + ht)
    let Bx := (q₁+q₂+1) * (fieldFiberBound+hx)
    let missing := fun F => rareWorlds (limbs := limbs) (reps := reps) fits outside rounds F
      (fun r : PhysicalReport A B => score r.1.1) (fun r => root r.1.1) ht hx
    Pr{let z ← (do let F ← signedOutputs outside secret shake (physicalReportClient P choose) log
                   Prod.mk F <$> ($ᵗ (World limbs reps) : ProbComp _))}[z.2 ∈ missing z.1] ≤
      ((limbs * Bt * Nx + (1+Fintype.card R)*Bx*Nt : Nat) : ENNReal) / (Nt*Nx : Nat) := by
  classical
  dsimp only
  apply prEvent_bind_le_of_forall_le_of_support
  intro F supported
  rw [prEvent_map, SampleableType.prEvent_uniformSample]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply scale_probability Fintype.card_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  exact signed_union rounds fits indexFits outside secret shake (physicalReportClient P choose) log
    (physicalReportClient_shaBudget P choose q₁ q₂ budget childBudget)
    (fun r => score r.1.1) (fun r => root r.1.1) F supported ht hx

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

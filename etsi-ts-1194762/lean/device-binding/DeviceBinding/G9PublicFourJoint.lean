-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicFourComparison


namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal Star
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

variable {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
  (outside : PublicSHA) (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)
  (s : Selection C outside dev) (P : OracleComp RawSHA A) (score : A → Bool)
  (cfg : DeviceConfig) (cut : ℕ)

abbrev Response (n : ℕ) (A : Type) := Result 4 n BindingDigest A
def joint : ProbComp (Response n A) :=
  search (simulateQ (route C number outside) P) score (pick C number outside msg dev s)

def ScalarCollision (z : Response n A) : Prop :=
  let H := sha C number outside z.1.1
  ∃ rs, z.1.2.2 = some rs ∧ ∃ i : Fin 3,
    let m₁ := b0Key (msg z.1.2.1 i) (mixedScalarDST i)
    let m₂ := b0Key (msg (rs i.castSucc).2 i) (mixedScalarDST i)
    m₁ ≠ m₂ ∧ H m₁ = H m₂

def DeviceAlias (z : Response n A) : Prop :=
  let H := sha C number outside z.1.1
  ∃ rs, z.1.2.2 = some rs ∧
    let x := (dev z.1.2.1).key
    let y := (dev (rs (Fin.last 3)).2).key
    x ≠ y ∧ preimage H x = preimage H y

def Heavy (z : Response n A) : Prop :=
  cut < badRoots cfg (sha C number outside z.1.1) (dev z.1.2.1).key

/-- All four replays run the same program, and the same outside
function is used throughout. The words are recomputed by the actual
two-block and device derivations, including on repeated raw queries. -/
def Partners (z : Response n A) : Prop :=
  let H := sha C number outside z.1.1
  let a := z.1.2.1
  a = run P H ∧ ∃ rs, z.1.2.2 = some rs ∧
    (∀ i : Fin 3,
      let r := rs i.castSucc
      let old := msg a i
      let next := changeFirst H i old r.1
      r.2 = run P next ∧ score r.2 = true ∧ msg r.2 i = old ∧
        viewAt next i (msg r.2 i) ≠ viewAt H i old) ∧
    (let r := rs (Fin.last 3)
     let old := (dev a).key
     let next := substitute H old r.1
     r.2 = run P next ∧ score r.2 = true ∧ (dev r.2).key = old ∧
       Compatible (reply cfg H old) (reply cfg next (dev r.2).key))

theorem matched_partners {z : Response n A}
    (seen : z ∈ support (joint C number outside msg dev s P score))
    (ok : Matched (atIndex (pick C number outside msg dev s)) (comparison C number outside msg dev P cfg cut) z)
    (clean : ¬ ScalarCollision C number outside msg z)
    (distinct : ¬ DeviceAlias C number outside dev z)
    (small : ¬ Heavy C number outside dev cfg cut z) :
    Partners C number outside msg dev P score cfg z := by
  obtain ⟨eq,_,rs,retained,all⟩ :=
    search_sound (simulateQ (route C number outside) P) score (pick C number outside msg dev s)
      (comparison C number outside msg dev P cfg cut) seen ok
  rw [exactRun] at eq
  refine ⟨eq,rs,retained,fun i => ?_,?_⟩
  · obtain ⟨_,diff,child,same,scored⟩ := all i.castSucc
    rw [exactRun,update,scalar_address C number outside msg dev s _ _ z.1.1] at child
    have equal : msg (rs i.castSucc).2 i = msg z.1.2.1 i := by
      by_contra ne
      refine clean ⟨rs,retained,i,fun bad => ne (b0Key_injective _ bad.symm),?_⟩
      simp only [pick,Fin.snoc_castSucc] at same
      rw [at_seed,at_seed]
      exact (congrArg Prod.snd (Sum.inl.inj (number.injective same))).symm
    refine ⟨child,scored,equal,?_⟩
    simp only [comparison,Fin.snoc_castSucc,decide_eq_true_eq] at diff
    rw [equal,eq]
    exact diff
  · obtain ⟨_,diff,child,same,scored⟩ := all (Fin.last 3)
    rw [exactRun,update,device_address C number outside msg dev s _ z.1.1] at child
    have equal : (dev (rs (Fin.last 3)).2).key = (dev z.1.2.1).key := by
      by_contra ne
      refine distinct ⟨rs,retained,Ne.symm ne,?_⟩
      rw [← device_address C number outside msg dev s, ← device_address C number outside msg dev s, same]
    refine ⟨child,scored,equal,?_⟩
    unfold Heavy at small
    rw [eq] at small
    simp only [comparison,Fin.snoc_last,clipped,Nat.le_of_not_gt small,ite_true,
      goodRoot,decide_eq_true_eq] at diff
    rw [equal,eq]
    exact diff

/-- The extra fibre and collision terms are explicit exceptions,
not hypotheses. The number of runs includes failed alternatives. -/
theorem four_first_accepting {q : Nat} (costP : IsQueryBoundP P (fun _ => True) q) :
    ((fun z => (z.1.1,z.1.2.1)) <$> joint C number outside msg dev s P score =ᵈ
      (fun c => (c,run P (sha C number outside c))) <$> ($ᵗ (Words n) : ProbComp _)) ∧
    Pr{let z ← joint C number outside msg dev s P score}[score z.1.2.1 = true ∧
      ¬ Partners C number outside msg dev P score cfg z ∧ ¬ ScalarCollision C number outside msg z ∧
      ¬ DeviceAlias C number outside dev z ∧ ¬ Heavy C number outside dev cfg cut z] ≤
        (((q+4 : ℕ) : ℝ≥0∞) * max bbsFiberBound cut) / Fintype.card BindingDigest ∧
    expRuns (joint C number outside msg dev s P score) ≤ 1 + ((q+4 : ℕ) : ℝ≥0∞) := by
  let client := simulateQ (route C number outside) P
  have h := budget C number P outside costP
  refine ⟨?_,?_,search_cost client score _ (owner number) (role C number outside msg dev s) h⟩
  · have m := search_marginal client score (pick C number outside msg dev s)
    simp only [client,exactRun] at m
    exact m
  · refine (prEvent_mono_of_support _ _ _ ?_).trans
      (search_failure client score _ (owner number) (role C number outside msg dev s) h
        (comparison C number outside msg dev P cfg cut)
        (fun c _ => comparison_bound C number outside msg dev s P cfg cut c))
    exact fun z hz bad => ⟨bad.1,fun ok => bad.2.1
      (matched_partners C number outside msg dev s P score cfg cut hz ok bad.2.2.1 bad.2.2.2.1 bad.2.2.2.2)⟩

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicScalarTable
/-! One joint first-accepting search for the three scalar slots of one
physical execution. Failure includes every accepted centre lacking actual
successful partners at the three original payloads, except for an explicit
collision between distinct public B0 inputs on a retained pair. -/
namespace DeviceBinding.SharedShaReplay.FourEntry.PublicScalars
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal Star
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

variable {n : ℕ} (number : Coordinate ≃ Fin n)
variable {A : Type} (P : OracleComp RawSHA A) (outside : PublicSHA)
    (score : A → Bool) (msg : A → Fin 3 → ByteArray)

abbrev Response (n : ℕ) (A : Type) := Result 3 n BindingDigest A
def joint : ProbComp (Response n A) :=
  search (simulateQ (route number outside) P) score (pick number outside msg)

def compareAt (c : Words n) (i : Fin 3) (_old w : BindingDigest) : Bool :=
  let H := sha number outside c
  let text := msg (run P H) i
  decide (viewAt (changeFirst H i text w) i text ≠ viewAt H i text)

def Pairs (z : Response n A) : Prop :=
  let H := sha number outside z.1.1
  let a := z.1.2.1
  z.1.2.1 = run P H ∧ ∃ rs, z.1.2.2 = some rs ∧ ∀ i,
    let old := msg a i
    let next := changeFirst H i old (rs i).1
    (rs i).2 = run P next ∧ score (rs i).2 = true ∧ msg (rs i).2 i = old ∧
      viewAt next i (msg (rs i).2 i) ≠ viewAt H i old

def Collision (z : Response n A) : Prop :=
  let H := sha number outside z.1.1
  ∃ rs, z.1.2.2 = some rs ∧ ∃ i,
    let m₁ := b0Key (msg z.1.2.1 i) (mixedScalarDST i)
    let m₂ := b0Key (msg (rs i).2 i) (mixedScalarDST i)
    m₁ ≠ m₂ ∧ H m₁ = H m₂

private theorem compare_bound (c : Words n) (i : Fin 3) :
    let j := pick number outside msg (run (simulateQ (route number outside) P) c) i
    compareAt number P outside msg c i (c j) (c j) = false ∧
      (Finset.univ.filter fun w => compareAt number P outside msg c i (c j) w = false).card ≤
        bbsFiberBound := by
  intro j
  let H := sha number outside c
  let text := msg (run P H) i
  have self : changeFirst H i text (c j) = H := by
    dsimp only [j]
    rw [exactRun]
    change changeFirst (sha number outside c) i (msg (run P (sha number outside c)) i) _ = _
    rw [← replay_eq, Function.update_eq_self]
  constructor
  · change decide (viewAt (changeFirst H i text (c j)) i text ≠ viewAt H i text) = false
    rw [self]
    simp
  · apply le_trans _ (scalarReplay_fiber H i text (viewAt H i text))
    apply Finset.card_le_card
    intro w hit
    have same := (Finset.mem_filter.mp hit).2
    simp only [compareAt,decide_eq_false_iff_not,ne_eq,not_not] at same
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, same⟩

theorem matched_pairs {z : Response n A} (hz : z ∈ support (joint number P outside score msg))
    (ok : Matched (atIndex (pick number outside msg)) (compareAt number P outside msg) z)
    (safe : ¬ Collision number outside msg z) :
    Pairs number P outside score msg z := by
  obtain ⟨eq,_,rs,retained,all⟩ :=
    search_sound (simulateQ (route number outside) P) score (pick number outside msg)
      (compareAt number P outside msg) hz ok
  rw [exactRun] at eq
  refine ⟨eq,rs,retained,fun i => ?_⟩
  obtain ⟨_,diff,child,same,scored⟩ := all i
  rw [exactRun,replay_eq] at child
  have equal : msg (rs i).2 i = msg z.1.2.1 i := by
    by_contra ne
    refine safe ⟨rs,retained,i,fun bad => ne (b0Key_injective _ bad.symm),?_⟩
    rw [at_seed,at_seed]
    exact (congrArg Prod.snd (number.injective same)).symm
  refine ⟨child,scored,equal,?_⟩
  simp only [compareAt,decide_eq_true_eq] at diff
  rw [equal,eq]
  exact diff

/-- Count actual calls to the complete scored program. Q includes the
verification calls made inside P. The public SHA table outside the B1
coordinates is fixed and is the same on every replay. -/
theorem joint_first_accepting {q : Nat} (costP : IsQueryBoundP P (fun _ => True) q) :
    ((fun z => (z.1.1,z.1.2.1)) <$> joint number P outside score msg =ᵈ
      (fun c => (c,run P (sha number outside c))) <$> ($ᵗ (Words n) : ProbComp _)) ∧
    Pr{let z ← joint number P outside score msg}[score z.1.2.1 = true ∧
      ¬ Pairs number P outside score msg z ∧ ¬ Collision number outside msg z] ≤
        (((q+3 : ℕ) : ℝ≥0∞) * bbsFiberBound) / Fintype.card BindingDigest ∧
    expRuns (joint number P outside score msg) ≤ 1 + ((q+3 : ℕ) : ℝ≥0∞) := by
  let client := simulateQ (route number outside) P
  have h := budget number P outside costP
  refine ⟨?_,?_,search_cost client score _ (owner number) (role number outside msg) h⟩
  · have marginalEq := search_marginal client score (pick number outside msg)
    simp only [client,exactRun] at marginalEq
    exact marginalEq
  · refine (prEvent_mono_of_support _ _ _ ?_).trans
      (search_failure client score _ (owner number) (role number outside msg) h
        (compareAt number P outside msg) (fun c _ => compare_bound number P outside msg c))
    exact fun z hz bad => ⟨bad.1,fun ok => bad.2.1 (matched_pairs number P outside score msg hz ok bad.2.2)⟩

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicScalars

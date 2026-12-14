-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9ScalarCollision
import DeviceBinding.G9FieldTable
import DeviceBinding.DeviceTrialCollision

/-! # Adaptive B0 comparison for a fixed scalar replacement

Hold the original replay coordinates fixed. Forward all remaining reads
of both passes to the same sampled SHA table and compare the selected
B0 bytes in that table. The budget counts two passes, one lookup to
locate the first block and two comparison reads. -/

namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal Star FieldCells
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

/-- The eager byte table and the lazy, initially empty SHA cache give
the same answers on the entire adaptive reader. -/
theorem finiteRawLaw {A : Type} (P : OracleComp RawSHA A) (K : Finset ByteArray)
    (covers : AllQueriesSatisfy P (· ∈ K)) :
    (fun t => run P (extend K t)) <$> ($ᵗ (↥K → BindingDigest)) =ᵈ
      Prod.fst <$> runPublic (publicBbsReader P) (fun _ => none) := by
  let observe := fun g : ↥K → BindingDigest =>
    evalWithAnswerFn (QueryImpl.ofFn g) (restrictQueries K P covers)
  have read (H : PublicSHA) : observe (fun k => H k.val) = run P H :=
    evalWithAnswerFn_restrictQueries K P covers H
  have outside (t : ↥K → BindingDigest) : run P (extend K t) = observe t := by
    rw [← read]
    congr 1
    funext k
    simp [extend]
  -- Both laws hold for any auxiliary dimensions. Use their common
  -- uniform marginal on K, discarding the auxiliary coordinates.
  have law := (bbsPublicTable_uniform (limbs := 0) (reps := 0) (by decide) K).map observe
  rw [Functor.map_map] at law
  have eq : observe ∘ (fun z : BbsWorldDraw 0 0 K => fun k : ↥K => bbsPublicFunction z k.val) =
      fun z => run P (bbsPublicFunction z) := funext fun z => read (bbsPublicFunction z)
  rw [funext outside]
  refine law.symm.trans ?_
  change (observe ∘ (fun z : BbsWorldDraw 0 0 K => fun k : ↥K => bbsPublicFunction z k.val))
    <$> ($ᵗ (BbsWorldDraw 0 0 K)) =ᵈ _
  rw [eq]
  exact bbsPublicExecution (limbs := 0) (reps := 0) (by decide) P K covers

/-- Exact collision implies a collision of the P-256 representatives,
so the public birthday estimate applies to these two selected bytes. -/
theorem finiteRawCollision (select : OracleComp RawSHA (ByteArray × ByteArray))
    {q : ℕ} (cost : IsQueryBoundP select (fun _ => True) q)
    (K : Finset ByteArray) (covers : AllQueriesSatisfy (checkedAddresses select) (· ∈ K)) :
    Pr{let t ← $ᵗ (↥K → BindingDigest)}[
      let a := run select (extend K t)
      a.1 ≠ a.2 ∧ extend K t a.1 = extend K t a.2] ≤
      (((q+2) * ((q+2)-1) / 2 : ℕ) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹) := by
  have law := (finiteRawLaw (checkedAddresses select) K covers).prEvent_eq
    (fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 = z.2.2)
  have same : publicBbsReader (checkedAddresses select) = compareShaCells id (publicBbsReader select) := by
    simp only [publicBbsReader,checkedAddresses,compareShaCells,simulateQ_bind,
      simulateQ_spec_query,simulateQ_pure,id]
  have fixed (H : PublicSHA) : run (checkedAddresses select) H =
      let a := run select H
      (a,H a.1,H a.2) := by
    simp only [checkedAddresses,run,simulateQ_bind,simulateQ_spec_query,simulateQ_pure]
    rfl
  simp only [prEvent_map, same, fixed] at law
  exact law.trans_le (comparedShaCells_collision_le id Function.injective_id _ _
    (publicBbsReader_budget select _ cost))

variable {A : Type} (msg : A → Fin 3 → ByteArray) (P : OracleComp RawSHA A)
  {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n)

private def original (c : Words n) (k : ByteArray) : Option BindingDigest :=
  (locate C number k).map c

private def replay (c : Words n) (key : ByteArray) (w : BindingDigest)
    (k : ByteArray) : Option BindingDigest :=
  if k = key then some w else original C number c k

def scalarAddresses (c : Words n) (i : Fin 3) (w : BindingDigest) :
    OracleComp RawSHA (ByteArray × ByteArray) := do
  let a ← simulateQ (trialPort (original C number c)) P
  let left := b0Key (msg a i) (mixedScalarDST i)
  let seed ← RawSHA.query left
  let key := blockKey seed.val 1 (mixedScalarDST i)
  let a' ← simulateQ (trialPort (replay C number c key w)) P
  pure (left,b0Key (msg a' i) (mixedScalarDST i))

private theorem scalarAddresses_budget {q : ℕ} (costP : IsQueryBoundP P (fun _ => True) q)
    (c : Words n) (i : Fin 3) (w : BindingDigest) :
    IsQueryBoundP (scalarAddresses msg P C number c i w) (fun _ => True) (2 * q + 1) := by
  rw [show 2*q+1 = q + (1+(q+0)) by omega]
  exact isQueryBoundP_bind (trialPort_budget P _ _ costP) fun _ _ =>
    isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) fun _ _ =>
      isQueryBoundP_bind (trialPort_budget P _ _ costP) fun _ _ => isQueryBoundP_pure _ _ 0

private theorem scalarAddresses_exact (outside : PublicSHA)
    (c : Words n) (i : Fin 3) (w : BindingDigest) :
    let a := run (scalarAddresses msg P C number c i w) outside
    (a.1 ≠ a.2 ∧ outside a.1 = outside a.2) ↔ scalarTrial msg P (sha C number outside c) i w := by
  have full : (fun k => (original C number c k).getD (outside k)) = sha C number outside c := by
    funext k
    unfold original sha
    cases locate C number k <;> rfl
  have next (key : ByteArray) :
      (fun k => (replay C number c key w k).getD (outside k)) =
        Function.update (sha C number outside c) key w := by
    funext k
    by_cases h : k = key
    · simp [replay,h]
    · simp only [replay,h,ite_false,Function.update_of_ne h]
      exact congrFun full k
  have result : run (scalarAddresses msg P C number c i w) outside =
      let H := sha C number outside c
      let m := msg (run P H) i
      (b0Key m (mixedScalarDST i), b0Key (msg (run P (changeFirst H i m w)) i) (mixedScalarDST i)) := by
    let a := run (simulateQ (trialPort (original C number c)) P) outside
    let key := blockKey (outside (b0Key (msg a i) (mixedScalarDST i))).val 1 (mixedScalarDST i)
    simp only [scalarAddresses, run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
    change (b0Key (msg a i) _, b0Key (msg (run (simulateQ (trialPort (replay C number c key w)) P)
      outside) i) _) = _
    dsimp only [key,a]
    rw [trialPort_exact, full, trialPort_exact, next]
    simp only [changeFirst, cell, firstAddress, at_seed]
    rfl
  dsimp only
  rw [result]
  simp only [scalarTrial,at_seed]

/-- A common finite footprint for all original replay coordinates and
all replacement words. Only the query bound enters the loss. -/
def scalarTrialKeys : Finset ByteArray :=
  Finset.univ.biUnion (fun p : Words n × Fin 3 × BindingDigest =>
    possibleQueryKeys (checkedAddresses (scalarAddresses msg P C number p.1 p.2.1 p.2.2)))

def scalarBirthday (q : ℕ) : ℝ≥0∞ :=
  (((2*q+3) * ((2*q+3)-1) / 2 : ℕ) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)

theorem scalarTrial_bound {q : ℕ} (costP : IsQueryBoundP P (fun _ => True) q)
    (K : Finset ByteArray) (covers : scalarTrialKeys msg P C number ⊆ K)
    (c : Words n) (i : Fin 3) (w : BindingDigest) :
    Pr{let t ← $ᵗ (↥K → BindingDigest)}[
      scalarTrial msg P (sha C number (extend K t) c) i w] ≤ scalarBirthday q := by
  have footprint : AllQueriesSatisfy (checkedAddresses (scalarAddresses msg P C number c i w))
      (· ∈ K) := by
    apply (allQueriesSatisfy_possibleQueryKeys _).mono
    intro k hk
    apply covers
    exact Finset.mem_biUnion.mpr ⟨(c,i,w),Finset.mem_univ _,hk⟩
  have bound := finiteRawCollision _ (scalarAddresses_budget msg P C number costP c i w) K footprint
  exact (prEvent_mono _ _ _ (fun t h =>
    (scalarAddresses_exact msg P C number (extend K t) c i w).mpr h)).trans bound

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour

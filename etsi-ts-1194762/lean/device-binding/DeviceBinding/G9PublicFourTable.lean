-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicScalarJoint

/-! One physical SHA table for all three B1 families and a finite cover of real binding preimages. -/
namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

abbrev Coordinate (b : ℕ) := (Fin 3 × BindingDigest) ⊕ Fin b
abbrev Words (n : ℕ) := Fin n → BindingDigest

structure Cover (b : ℕ) where
  root : Fin b ↪ ByteArray
  formed : ∀ i, ∃ d t, root i = bindingAddress d t

variable {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n)

def owner (j : Fin n) : Fin 4 :=
  Sum.elim (fun p => p.1.castSucc) (fun _ => 3) (number.symm j)
def addr : Coordinate b → ByteArray :=
  Sum.elim (fun p => blockKey p.2.val 1 (mixedScalarDST p.1)) C.root
def address (j : Fin n) := addr C (number.symm j)

theorem at_number (x : Coordinate b) : address C number (number x) = addr C x := by
  simp [address]

theorem short (i : Fin 3) (d : BindingDigest) :
    (blockKey d.val 1 (mixedScalarDST i)).size ≤ 108 := by
  rw [blockKey_size]
  fin_cases i <;> decide

theorem long (j : Fin b) : 113 ≤ (C.root j).size := by
  obtain ⟨d,t,h⟩ := C.formed j
  rw [h]; exact bindingAddress_size_lower _ _

theorem addr_injective : Function.Injective (addr C) := by
  rintro (⟨i,d⟩|j) (⟨k,e⟩|l) eq
  · change blockKey d.val 1 (mixedScalarDST i) = blockKey e.val 1 (mixedScalarDST k) at eq
    have size := congrArg ByteArray.size eq
    rw [blockKey_size,blockKey_size] at size
    have inj : Function.Injective (fun i : Fin 3 => (mixedScalarDST i).size) := by
      intro i l
      fin_cases i <;> fin_cases l <;> decide
    have same := inj (show (mixedScalarDST i).size = (mixedScalarDST k).size from Nat.add_left_cancel size)
    subst k
    exact congrArg Sum.inl (Prod.ext rfl (blockKey_digest_injective _ _ eq))
  · have h := short i d
    change blockKey d.val 1 (mixedScalarDST i) = C.root l at eq
    rw [eq] at h
    have := long C l
    omega
  · have h := short k e
    change C.root j = blockKey e.val 1 (mixedScalarDST k) at eq
    rw [← eq] at h
    have := long C j
    omega
  · exact congrArg Sum.inr (C.root.injective eq)

theorem address_injective : Function.Injective (address C number) :=
  (addr_injective C).comp number.symm.injective

def locate (k : ByteArray) : Option (Fin n) :=
  if h : ∃ j, k = address C number j then some (Classical.choose h) else none

theorem located (k : ByteArray) (j : Fin n) : locate C number k = some j ↔ k = address C number j := by
  unfold locate
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq => (Classical.choose_spec h).trans (congrArg (address C number) eq),
      fun eq => address_injective C number ((Classical.choose_spec h).symm.trans eq)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun eq => h ⟨j,eq⟩)

def sha (outside : PublicSHA) (c : Words n) (k : ByteArray) :=
  match locate C number k with
  | none => outside k
  | some j => c j

theorem at_address (outside : PublicSHA) (c : Words n) (j : Fin n) :
    sha C number outside c (address C number j) = c j := by
  simp [sha, (located C number _ j).mpr rfl]

theorem at_seed (outside : PublicSHA) (c : Words n) (i : Fin 3) (msg : ByteArray) :
    sha C number outside c (b0Key msg (mixedScalarDST i)) = outside (b0Key msg (mixedScalarDST i)) := by
  unfold sha
  split
  · rfl
  · rename_i j h
    have e := (located C number _ j).mp h
    unfold address at e
    cases eqj : number.symm j with
    | inl p =>
      rw [eqj] at e
      exact (b0Key_ne_blockKey_normalized msg (mixedScalarDST i) (mixedScalarDST p.1)
        p.2.val 1 (by fin_cases i <;> decide)
        (by generalize p.1 = r; fin_cases r <;> decide) e).elim
    | inr l =>
      rw [eqj] at e
      obtain ⟨d,t,eq⟩ := C.formed l
      exact (bindingAddress_ne_b0 d t _ _ (eq.symm.trans e.symm)).elim

theorem at_message (outside : PublicSHA) (c : Words n) (k : ByteArray)
    (wide : 108 < k.size) (framed : ∀ d t, k ≠ bindingAddress d t) :
    sha C number outside c k = outside k := by
  unfold sha
  split
  · rfl
  · rename_i j h
    have e := (located C number _ j).mp h
    unfold address at e
    cases eq : number.symm j with
    | inl p =>
      rw [eq] at e
      rw [e] at wide
      exact ((not_lt_of_ge (short p.1 p.2)) wide).elim
    | inr l =>
      rw [eq] at e
      obtain ⟨d,t,eq'⟩ := C.formed l
      exact (framed d t (e.trans eq')).elim

theorem update (outside : PublicSHA) (c : Words n) (j : Fin n) (w : BindingDigest) :
    sha C number outside (Function.update c j w) = Function.update (sha C number outside c) (address C number j) w := by
  funext k
  by_cases eq : k = address C number j
  · subst k
    simp only [at_address,Function.update_self]
  rw [Function.update_of_ne eq]
  unfold sha
  split
  · rfl
  · rename_i j' hj
    exact Function.update_of_ne (show j' ≠ j from fun same => eq ((located C number _ j).mp (same ▸ hj))) ..

def route (outside : PublicSHA) :
    QueryImpl RawSHA (OracleComp (Fin n →ₒ BindingDigest)) := fun k =>
  match locate C number k with
  | none => pure (outside k)
  | some j => (Fin n →ₒ BindingDigest).query j

variable {A : Type} (P : OracleComp RawSHA A) (outside : PublicSHA)

theorem exactRun (c : Words n) :
    run (simulateQ (route C number outside) P) c = run P (sha C number outside c) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind k next ih =>
    simp only [run, simulateQ_bind, simulateQ_spec_query]
    unfold route sha
    split <;> simp <;> exact ih _

theorem budget {q : Nat} (h : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (simulateQ (route C number outside) P) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing q with
  | pure _ => simp
  | query_bind k next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query, route]
    split
    · simp only [pure_bind]
      exact (ih _ (h.2 _)).mono (by simp)
    · rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun w => ih w (h.2 _)⟩


end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour

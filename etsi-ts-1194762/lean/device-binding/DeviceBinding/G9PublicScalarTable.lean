-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicVisitProgram
import DeviceBinding.G9PublicScalarPartners

/-! Route scalar B1 coordinates of the three slots through one public
SHA-256 table. Independent coordinates are indexed by actual input bytes.
The outside function supplies every other cell including both other XMD blocks. -/
namespace DeviceBinding.SharedShaReplay.FourEntry.PublicScalars
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

abbrev Coordinate := Fin 3 × BindingDigest
abbrev Words (n : ℕ) := Fin n → BindingDigest
variable {n : ℕ} (number : Coordinate ≃ Fin n)
def owner (j : Fin n) := (number.symm j).1
def address (j : Fin n) := blockKey (number.symm j).2.val 1 (mixedScalarDST (owner number j))

theorem address_number (i : Fin 3) (d : BindingDigest) :
    address number (number (i,d)) = blockKey d.val 1 (mixedScalarDST i) := by
  simp [address,owner]

theorem address_injective : Function.Injective (address number) := by
  intro j k eq
  have size := congrArg ByteArray.size eq
  rw [address,address,blockKey_size,blockKey_size] at size
  have same : owner number j = owner number k := by
    have inj : Function.Injective (fun i : Fin 3 => (mixedScalarDST i).size) := by
      intro i l
      fin_cases i <;> fin_cases l <;> decide
    exact inj (Nat.add_left_cancel size)
  rw [address,address,same] at eq
  exact number.symm.injective (Prod.ext same (blockKey_digest_injective _ _ eq))

def locate (k : ByteArray) : Option (Fin n) :=
  if h : ∃ j, k = address number j then some (Classical.choose h) else none

theorem located (k : ByteArray) (j : Fin n) : locate number k = some j ↔ k = address number j := by
  unfold locate
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq => (Classical.choose_spec h).trans (congrArg (address number) eq),
      fun eq => address_injective number ((Classical.choose_spec h).symm.trans eq)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun eq => h ⟨j,eq⟩)

def sha (outside : PublicSHA) (c : Words n) (k : ByteArray) :=
  match locate number k with
  | none => outside k
  | some j => c j

theorem at_address (outside : PublicSHA) (c : Words n) (j : Fin n) :
    sha number outside c (address number j) = c j := by
  simp [sha, (located number _ j).mpr rfl]

theorem at_seed (outside : PublicSHA) (c : Words n) (i : Fin 3) (msg : ByteArray) :
    sha number outside c (b0Key msg (mixedScalarDST i)) = outside (b0Key msg (mixedScalarDST i)) := by
  unfold sha
  split
  · rfl
  · rename_i j h
    exact (b0Key_ne_blockKey_normalized msg (mixedScalarDST i) (mixedScalarDST (owner number j))
      (number.symm j).2.val 1 (by fin_cases i <;> decide)
      (by generalize owner number j = r; fin_cases r <;> decide) ((located number _ j).mp h)).elim

theorem update (outside : PublicSHA) (c : Words n) (j : Fin n) (w : BindingDigest) :
    sha number outside (Function.update c j w) = Function.update (sha number outside c) (address number j) w := by
  funext k
  by_cases eq : k = address number j
  · subst k
    simp only [at_address,Function.update_self]
  rw [Function.update_of_ne eq]
  unfold sha
  split
  · rfl
  · rename_i j' hj
    exact Function.update_of_ne (show j' ≠ j from fun same => eq ((located number _ j).mp (same ▸ hj))) ..

def route (outside : PublicSHA) :
    QueryImpl RawSHA (OracleComp (Fin n →ₒ BindingDigest)) := fun k =>
  match locate number k with
  | none => pure (outside k)
  | some j => (Fin n →ₒ BindingDigest).query j

variable {A : Type} (P : OracleComp RawSHA A) (outside : PublicSHA)

theorem exactRun (c : Words n) :
    run (simulateQ (route number outside) P) c = run P (sha number outside c) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind k next ih =>
    simp only [run, simulateQ_bind, simulateQ_spec_query]
    unfold route sha
    split <;> simp <;> exact ih _

theorem budget {q : Nat} (h : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (simulateQ (route number outside) P) (fun _ => True) q := by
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

variable (msg : A → Fin 3 → ByteArray)

def pick (a : A) (i : Fin 3) :=
  number (i,outside (b0Key (msg a i) (mixedScalarDST i)))

theorem role (a : A) (i : Fin 3) : owner number (pick number outside msg a i) = i := by
  simp [owner,pick]

theorem pick_eq (a : A) (i : Fin 3) (c : Words n) :
    address number (pick number outside msg a i) = cell (sha number outside c) i (msg a i) := by
  rw [pick,address_number,cell,firstAddress,at_seed]

theorem replay_eq (a : A) (i : Fin 3) (c : Words n) (w : BindingDigest) :
    sha number outside (Function.update c (pick number outside msg a i) w) =
      changeFirst (sha number outside c) i (msg a i) w := by
  rw [update, pick_eq number outside msg a i c, changeFirst]

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicScalars

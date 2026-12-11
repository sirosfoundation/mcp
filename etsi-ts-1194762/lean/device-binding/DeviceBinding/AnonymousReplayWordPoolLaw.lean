-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousReplayWordPool
import DeviceBinding.AnonymousSearchAuxiliary

/-! One public random table supplies the original, transfer, field and BBS words. -/
namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaReplay SharedShaXmd
open SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryCommon

abbrev PoolIndex (reps T U V : Nat) := (Fin T × Fin reps) ⊕ Fin U ⊕ Fin V

def poolByte {reps T U V : Nat} : PoolIndex reps T U V → ByteArray
  | .inl (i,t) => poolKey 0 i.val t.val
  | .inr (.inl i) => poolKey 1 i.val 0
  | .inr (.inr i) => poolKey 2 i.val 0

def basePoolEmbedding (reps T U V : Nat) : (ByteArray ⊕ PoolIndex reps T U V) ↪ ByteArray where
  toFun := Sum.elim (replayAddress 0) poolByte
  inj' := by
    rintro (a|⟨i,t⟩|j|k) (b|⟨l,u⟩|m|n) h <;>
      simp_all [poolByte,poolKey,replayAddress_eq_iff,Fin.ext_iff]

/-- Every adaptive client of these logical addresses, including a sequence
which repeatedly asks for the same candidate, has its ordinary byte-table law. -/
theorem basePool_uniform_run {reps T U V : Nat} {A : Type}
    (P : OracleComp (Signing.Table.Spec (ByteArray ⊕ PoolIndex reps T U V) BindingDigest) A) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (ReplayTable.embedProgram (basePoolEmbedding reps T U V) P) (fun _ => none) =
      Signing.Table.run (fun _ => $ᵗ BindingDigest) P (fun _ => none) :=
  ReplayTable.embedProgram_uniform_run _ _

/-- The projection gives exactly the search's existing vectors, with one
independent draw at every repetition/trial location, even when some caps vanish. -/
def basePoolTable (K : Type) (reps T U V : Nat) :
    ((K ⊕ PoolIndex reps T U V) → BindingDigest) ≃
      (K → BindingDigest) × SearchCoins reps T U × (Fin V → BindingDigest) where
  toFun f := (fun k => f (.inl k), (fun i t => f (.inr (.inl (i,t))),
    fun j => f (.inr (.inr (.inl j)))), fun j => f (.inr (.inr (.inr j))))
  invFun z := Sum.elim z.1 (Sum.elim (fun p => z.2.1.1 p.1 p.2) (Sum.elim z.2.1.2 z.2.2))
  left_inv f := by funext x; rcases x with (k|⟨i,t⟩|j|j) <;> rfl
  right_inv _ := rfl

theorem basePool_words_uniform (K : Type) [Fintype K] (reps T U V : Nat) :
    (basePoolTable K reps T U V) <$> ($ᵗ ((K ⊕ PoolIndex reps T U V) → BindingDigest)) =ᵈ
      ($ᵗ ((K → BindingDigest) × SearchCoins reps T U × (Fin V → BindingDigest))) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (basePoolTable K reps T U V).bijective

end DeviceBinding.AnonymousEnrollment

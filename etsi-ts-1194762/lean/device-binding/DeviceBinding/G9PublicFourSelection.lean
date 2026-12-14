-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicFourTable


namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal Star
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8000


/-- The device selector is a real framed message, not an unconstrained digest. -/
structure DeviceFrame where
  statement : ByteArray
  nonce : ByteArray
  holderNonce : ByteArray
  nonceLen : nonce.size = 32
  tail : DeviceBindingTailBytes

def DeviceFrame.key (x : DeviceFrame) : LogicalDeviceKey :=
  (deviceMessageAddress x.statement x.nonce x.holderNonce, x.tail)

def preimage (H : PublicSHA) (k : LogicalDeviceKey) := bindingAddress (H k.1) k.2

variable {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
  (outside : PublicSHA) (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)

structure Selection where
  rootIndex : A → Fin b
  covers : ∀ a, C.root (rootIndex a) = preimage outside (dev a).key

/-- Use an image of actual preimages, so repeated addresses share a cell
even if distinct typed inputs have collided. -/
theorem finiteSelection [Finite A] : ∃ b : ℕ, ∃ C : Cover b, Nonempty (Selection C outside dev) := by
  let f := fun a => preimage outside (dev a).key
  let : Fintype (Set.range f) := (Set.finite_range f).fintype
  let b := Fintype.card (Set.range f)
  let e : (Set.range f) ≃ Fin b := Fintype.equivFin _
  let root : Fin b ↪ ByteArray := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have formed : ∀ i, ∃ d t, root i = bindingAddress d t := by
    intro i
    obtain ⟨a,ha⟩ := (e.symm i).property
    exact ⟨outside (dev a).key.1,(dev a).key.2,ha.symm⟩
  refine ⟨b,⟨root,formed⟩,⟨⟨fun a => e ⟨f a, a, rfl⟩,fun a => ?_⟩⟩⟩
  change ((e.symm (e ⟨f a, a, rfl⟩)).val : ByteArray) = f a
  rw [e.symm_apply_apply]

variable (s : Selection C outside dev)
def pick (a : A) : Fin 4 → Fin n :=
  Fin.snoc (fun i => number (.inl (i,outside (b0Key (msg a i) (mixedScalarDST i)))))
    (number (.inr (s.rootIndex a)))

theorem role (a : A) (i : Fin 4) : owner number (pick C number outside msg dev s a i) = i := by
  cases i using Fin.lastCases with
  | last => rw [pick,Fin.snoc_last,owner,Equiv.symm_apply_apply]; rfl
  | cast j => simp [pick,owner]

theorem scalar_address (a : A) (i : Fin 3) (c : Words n) :
    address C number (pick C number outside msg dev s a i.castSucc) =
      cell (sha C number outside c) i (msg a i) := by
  rw [pick,Fin.snoc_castSucc,at_number,cell,firstAddress,at_seed]
  rfl

theorem at_preimage (c : Words n) (x : DeviceFrame) :
    preimage (sha C number outside c) x.key = preimage outside x.key := by
  simp only [preimage, DeviceFrame.key]
  rw [at_message C number outside c _ (registeredMessage_long _ _ _ x.nonceLen)
    (deviceMessageAddress_ne_binding _ _ _)]

theorem device_address (a : A) (c : Words n) :
    address C number (pick C number outside msg dev s a (Fin.last 3)) =
      preimage (sha C number outside c) (dev a).key := by
  rw [pick,Fin.snoc_last,at_number,at_preimage]
  exact s.covers a

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour

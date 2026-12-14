-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PhysicalSelection

/-! # One device cover before fixing the outside SHA function

For a finite family of raw clients, take the image of every reachable
binding tail paired with every message digest. Number the byte addresses
themselves, so every alias uses one coordinate. Only the lookup into that
fixed cover depends on the outside SHA function.
-/

namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire
open OracleComp OracleSpec SharedShaReplay SharedShaReplay.AuxiliaryTransfer
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour

set_option exponentiation.threshold 1024
open scoped Classical
noncomputable section

variable {W A : Type} [Finite W] (P : W → OracleComp RawSHA A) (frames : A → DeviceFrame)

/-- This covers arbitrary digests, including those unrelated to the table
that led the client to emit the selected device tail. -/
theorem reachable_binding_cover :
    ∃ (b : ℕ) (C : Cover b), ∀ (w : W) (a : A) (d : BindingDigest),
      bindingAddress d (selected (P w) frames a).key.2 ∈ Set.range C.root := by
  let : Fintype W := Fintype.ofFinite W
  let : ∀ w : W, Fintype (Set.range (run (P w))) := fun w => (finiteRuns (P w)).fintype
  let Input := ((w : W) × Set.range (run (P w))) × BindingDigest
  let address (x : Input) := bindingAddress x.2 (frames x.1.2.val).key.2
  let : Fintype (Set.range address) := (Set.finite_range address).fintype
  let b := Fintype.card (Set.range address)
  let index : Set.range address ≃ Fin b := Fintype.equivFin _
  let root : Fin b ↪ ByteArray := index.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have formed : ∀ i, ∃ d tail, root i = bindingAddress d tail := by
    intro i
    obtain ⟨x, equal⟩ := (index.symm i).property
    exact ⟨x.2, (frames x.1.2.val).key.2, equal.symm⟩
  refine ⟨b, ⟨root, formed⟩, ?_⟩
  intro w a d
  let x : Input := (⟨w, representative (P w) a⟩, d)
  let key : Set.range address := ⟨address x, x, rfl⟩
  refine ⟨index key, ?_⟩
  change (index.symm (index key)).val = key.val
  rw [index.symm_apply_apply]

/-- Every client in the family and every possible outside table use the
same cover. No finite type of arbitrary outputs or public tables is needed. -/
theorem selected_fixed_cover :
    ∃ (b : ℕ) (C : Cover b), ∀ (w : W) (outside : PublicSHA),
      Nonempty (Selection C outside (selected (P w) frames)) := by
  obtain ⟨b, C, hit⟩ := reachable_binding_cover P frames
  refine ⟨b, C, ?_⟩
  intro w outside
  have found (a : A) : ∃ i, C.root i = preimage outside (selected (P w) frames a).key :=
    hit w a (outside (selected (P w) frames a).key.1)
  choose whereAt correct using found
  exact ⟨⟨whereAt, correct⟩⟩

/-- A common numbering and a simultaneous choice of the selections. -/
theorem selected_numbered_cover :
    ∃ (b : ℕ) (C : Cover b) (n : ℕ),
      Nonempty ((Coordinate b ≃ Fin n) ×
        ((w : W) → (outside : PublicSHA) → Selection C outside (selected (P w) frames))) := by
  obtain ⟨b, C, selectable⟩ := selected_fixed_cover P frames
  exact ⟨b, C, Fintype.card (Coordinate b), ⟨Fintype.equivFin _, fun w outside =>
    Classical.choice (selectable w outside)⟩⟩

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire

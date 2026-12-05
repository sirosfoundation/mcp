-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliarySelectedAnchors
import DeviceBinding.ShakeForkAnchorBound

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Socket CanonicalFourSlot AuxiliaryXmd ENNReal

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- All raw inputs whose digest equality is tested by the selected collision
event, including the seed input of every selected field challenge. -/
def selectedAddresses {R : Type} [Fintype R] (rounds : R → SMRound)
    (sha : ByteArray → BindingDigest) (parsed : ParsedBindingTail pg v)
    (a : SelectedViews Obs limbs R) : Finset ByteArray := by
  classical
  let anchors := fun o : Obs => ({innerMessage pg v o.output, outerInput pg v sha parsed o.output} : Finset ByteArray)
  let fields := fun i : Option R =>
    let r := i.map rounds
    anchors (a.field i) ∪ {b0Key (roleInput r a.original.binding) (roleDST r),
      b0Key (roleInput r (a.field i).binding) (roleDST r)}
  exact anchors a.original ∪ anchors a.physical ∪ Finset.univ.biUnion (fun j => anchors (a.transfer j)) ∪
    Finset.univ.biUnion fields

theorem selectedCollision_cache {R : Type} [Fintype R] (rounds : R → SMRound)
    (sha : ByteArray → BindingDigest) (parsed : ParsedBindingTail pg v) (a : SelectedViews Obs limbs R)
    (cache : Cache) (covered : ∀ k ∈ selectedAddresses pg v rounds sha parsed a, cache k = some (sha k))
    (collision : selectedCollision pg v rounds sha parsed a) : RepresentativeCacheCollision cache := by
  classical
  let hit := fun (x y : ByteArray) (hx : x ∈ selectedAddresses pg v rounds sha parsed a)
      (hy : y ∈ selectedAddresses pg v rounds sha parsed a) (h : collideAt sha x y) =>
    (show RepresentativeCacheCollision cache from
      ⟨x, y, sha x, sha y, h.1, covered x hx, covered y hy, congrArg InnerDigestSigning.p256Representative h.2⟩)
  let inside := fun (o : Obs) (k : ByteArray) =>
    k = innerMessage pg v o.output ∨ k = outerInput pg v sha parsed o.output
  let addr := selectedAddresses pg v rounds sha parsed a
  have original {k} (h : inside a.original k) : k ∈ addr := by
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa [inside] using h)))
  have physical {k} (h : inside a.physical k) : k ∈ addr := by
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa [inside] using h)))
  have transfer (j : Fin limbs) {k} (h : inside (a.transfer j) k) : k ∈ addr := by
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, by simpa [inside] using h⟩))
  let seed := fun (i : Option R) (o : Obs) => b0Key (roleInput (i.map rounds) o.binding) (roleDST (i.map rounds))
  have field (i : Option R) {k} (h : inside (a.field i) k ∨ k = seed i a.original ∨ k = seed i (a.field i)) : k ∈ addr := by
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, by simpa [inside,seed,or_assoc,or_left_comm,or_comm] using h⟩)
  rcases collision with (h | h) | ⟨j,h | h⟩ | ⟨i,(h | h) | h⟩
  · exact hit _ _ (original (.inl rfl)) (physical (.inl rfl)) h
  · exact hit _ _ (original (.inr rfl)) (physical (.inr rfl)) h
  · exact hit _ _ (original (.inl rfl)) (transfer j (.inl rfl)) h
  · exact hit _ _ (original (.inr rfl)) (transfer j (.inr rfl)) h
  · exact hit _ _ (original (.inl rfl)) (field i (.inl (.inl rfl))) h
  · exact hit _ _ (original (.inr rfl)) (field i (.inl (.inr rfl))) h
  · exact hit _ _ (field i (.inr (.inl rfl))) (field i (.inr (.inr rfl))) h

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

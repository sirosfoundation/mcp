-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedMatched
import DeviceBinding.AnonymousRegisteredB0Collision

namespace DeviceBinding.AnonymousEnrollment.Search
open AcceptedTranscript Rewinding SharedShaReplay.AuxiliaryTrials Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open MultiUser MultiUser.DigestSigning OracleComp OracleSpec
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

/-- Two SHA preimages. For a binding digest, each preimage also depends on
the actual digest of the corresponding device message. -/
inductive SelectedComparison where
  | plain (left right : ByteArray)
  | outer (leftMessage rightMessage : ByteArray) (leftTail rightTail : DeviceBindingTailBytes)

def SelectedComparison.inputs (q : SelectedComparison) (H : ByteArray → BindingDigest) : ByteArray × ByteArray :=
  match q with
  | .plain x y => (x,y)
  | .outer x y a b => (bindingAddress (H x) a,bindingAddress (H y) b)

def anchorComparisons (a b : Obs) : List SelectedComparison :=
  let msg := fun o => innerMessage base.pedersen v o
  let tail := fun o => BindingTail.toBytes limbs base.transfer.reps (parsed.tail o)
  [.plain (msg a.output) (msg b.output),.outer (msg a.output) (msg b.output) (tail a.output) (tail b.output)]

noncomputable def selectedComparisons (p : Profile) (s : SelectedViews Obs limbs (PARoles p)) (bbs : Obs) : List SelectedComparison :=
  let anc := anchorComparisons base I v parsed s.original
  let byField := fun i : Option (PARoles p) =>
    let r := i.map (scheduledRound p)
    SelectedComparison.plain (b0Key (roleInput r s.original.binding) (roleDST r))
      (b0Key (roleInput r (s.field i).binding) (roleDST r)) :: anc (s.field i)
  .plain (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v s.original) ::
    (anc s.physical ++ (List.ofFn fun j => anc (s.transfer j)).flatten ++
      ((Finset.univ : Finset (Option (PARoles p))).toList.flatMap byField))

theorem selectedComparisons_detect (p : Profile) (s : SelectedViews Obs limbs (PARoles p)) (bbs : Obs)
    (H : ByteArray → BindingDigest)
    (bad : selectedCollision base.pedersen v (scheduledRound p) H parsed s ∨
      collideAt H (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v s.original)) :
    ∃ c ∈ selectedComparisons base I v parsed p s bbs, collideAt H (c.inputs H).1 (c.inputs H).2 := by
  classical
  have anchors (b : Obs) (h : anchorCollision base.pedersen v H parsed s.original b) :
      ∃ c ∈ anchorComparisons base I v parsed s.original b, collideAt H (c.inputs H).1 (c.inputs H).2 := by
    obtain inner | outer := h
    · exact ⟨_,List.mem_cons_self,inner⟩
    · refine ⟨.outer _ _ _ _, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      exact outer
  rcases bad with (h | ⟨j,h⟩ | ⟨i,h | h⟩) | h
  · obtain ⟨t,mem,hit⟩ := anchors _ h
    exact ⟨t, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ mem)),hit⟩
  · obtain ⟨t,mem,hit⟩ := anchors _ h
    exact ⟨t,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.mpr
      ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,mem⟩))),hit⟩
  · obtain ⟨t,mem,hit⟩ := anchors _ h
    exact ⟨t,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,by simp,List.mem_cons_of_mem _ mem⟩)),hit⟩
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,by simp,List.mem_cons_self⟩)),h⟩
  · exact ⟨_,List.mem_cons_self,h⟩

theorem selectedComparisons_length (p : Profile) (s : SelectedViews Obs limbs (PARoles p)) (bbs : Obs) :
    (selectedComparisons base I v parsed p s bbs).length =
      3 + 2 * limbs + 3 * Fintype.card (Option (PARoles p)) := by
  classical
  simp [selectedComparisons,anchorComparisons,List.length_flatten,List.length_flatMap,Function.comp_def,
    Nat.mul_comm,Nat.add_comm,Nat.add_assoc]
  omega

end DeviceBinding.AnonymousEnrollment.Search

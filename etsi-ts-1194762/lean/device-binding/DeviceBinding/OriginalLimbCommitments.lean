-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsSourceWords

namespace DeviceBinding.AcceptedTranscript

/-- On the registered, strictly ordered core vector the source's search
    for a signed attribute recovers its native commitment position. -/
theorem RequestLayout.idxOf_signed {limbs n L : Nat} (layout : RequestLayout limbs n L)
    (ordered : ((List.ofFn layout.indexes).map Fin.val).Pairwise (· < ·)) (j : Fin limbs) :
    ((List.ofFn layout.indexes).map Fin.val).idxOf (layout.limbsSignedIndex j).val =
      (layout.position j).val := by
  let keys := (List.ofFn layout.indexes).map Fin.val
  have unique : keys.Nodup := ordered.imp (fun lt eq => (Nat.ne_of_lt lt) eq)
  have bound : (layout.position j).val < keys.length := by simp [keys]
  have entry : keys[(layout.position j).val] = (layout.limbsSignedIndex j).val := by
    simpa [keys] using congrArg Fin.val (layout.atPosition j)
  exact entry ▸ unique.idxOf_getElem (layout.position j).val bound

/-- The selected source list consists of the original CD-5 commitment
    points at the signed indices, in the order of the device attribute.
    The admitted point interpretation is fixed for the entire vector. -/
theorem CD5SourceWords.limbCommitment_of_sourceView {E1 : Type} {limbs n L u : Nat}
    (source : CD5SourceWords E1 u n) (layout : RequestLayout limbs n L)
    (encode : E1 → Octets) (point : E1 → BlsG1) (selected : Fin limbs → E1)
    (ordered : ((List.ofFn layout.indexes).map Fin.val).Pairwise (· < ·))
    (view : ∀ j, (List.ofFn source.commitments)[
      ((List.ofFn layout.indexes).map Fin.val).idxOf (layout.limbsSignedIndex j).val]? = some (selected j)) :
    ∀ j, point (selected j) = (source.native encode point).commitments (layout.position j) := by
  intro j
  have atLimb := view j
  rw [layout.idxOf_signed ordered j] at atLimb
  have atSource : (List.ofFn source.commitments)[(layout.position j).val]? =
      some (source.commitments (layout.position j)) := by simp
  rw [atSource] at atLimb
  exact congrArg point (Option.some.inj atLimb).symm

/-- Reading the same original proof bytes ties the source-selected device
    limb to the native commitment vector used by that registered verifier. -/
theorem CanonicalSelectedBbsReadback.limbCommitment_of_original
    {E1 : Type} {limbs n L : Nat} {r : BbsEphRequest limbs n L} {envelope : Octets} {input : ByteArray}
    (wire : CanonicalSelectedBbsReadback r envelope input)
    (source : CD5SourceWords E1 (L - wire.credential.disclosed.length) n)
    (encode : E1 → Octets) (point : E1 → BlsG1) (selected : Fin limbs → E1)
    (original : source.frame encode = wire.credential.bbsProof)
    (first : ∀ i, readBlsG1 false (bytes (encode (source.firstPoints i))) = some (point (source.firstPoints i)))
    (commitments : ∀ i, readBlsG1 false (bytes (encode (source.commitments i))) = some (point (source.commitments i)))
    (responses : ∀ i, 0 < source.responses i ∧ source.responses i < blsOrder)
    (openings : ∀ i, 0 < source.openingsAndChallenge i ∧ source.openingsAndChallenge i < blsOrder)
    (width : L ≤ 128)
    (ordered : ((List.ofFn r.layout.layout.indexes).map Fin.val).Pairwise (· < ·))
    (view : ∀ j, (List.ofFn source.commitments)[
      ((List.ofFn r.layout.layout.indexes).map Fin.val).idxOf (r.layout.layout.limbsSignedIndex j).val]? =
        some (selected j)) :
    ∀ j, point (selected j) = wire.words.commitments (r.layout.layout.position j) := by
  have sourceRead := (source.readBbsProofWords encode point original first commitments responses openings
    wire.disclosedWidth wire.committedWidth width).2.2
  rw [wire.proofFrame, readBbsProofWords_frame wire.words wire.disclosedWidth wire.committedWidth
    width wire.proofCanonical] at sourceRead
  rw [Option.some.inj sourceRead]
  exact source.limbCommitment_of_sourceView r.layout.layout encode point selected ordered view

end DeviceBinding.AcceptedTranscript

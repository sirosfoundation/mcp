-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.OriginalLimbCommitments
import DeviceBinding.EphPreparedTransport

namespace DeviceBinding.AcceptedTranscript

/-- Mirror the envelope's ordered `a7-view-commitments` lookup on the
decoded CD5 point column. An absent position has no point. -/
def sourceLimbReads {Point : Type} (wanted committed : List Nat) (points : List Point) :
    List (Option Point) :=
  wanted.map (fun index => points[committed.idxOf index]?)

/-- A registered, strictly ordered core commitment column gives every
device limb exactly its original BBS point, in the attribute's order. -/
theorem sourceLimbReads_registered {Point : Type} {limbs n L : Nat}
    (layout : RequestLayout limbs n L) (points : Fin n → Point)
    (ordered : ((List.ofFn layout.indexes).map Fin.val).Pairwise (· < ·)) :
    sourceLimbReads ((List.ofFn layout.limbsSignedIndex).map Fin.val)
      ((List.ofFn layout.indexes).map Fin.val) (List.ofFn points) =
      List.ofFn (fun j => some (points (layout.position j))) := by
  simp only [sourceLimbReads, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply]
  have atSigned := layout.idxOf_signed ordered j
  simp only [List.map_ofFn] at atSigned
  rw [atSigned]
  simp

/-- The device receives the BLS operands and Pedersen generator pair from
the credential and registration. The plugin's own points supply the
remaining columns of the original EPH proof. -/
def RetainedEphPointRows.fromRegisteredCredential {Bls Tom : Type} {limbs n L reps : Nat}
    (rows : RetainedEphPointRows Bls Tom limbs reps) (layout : RequestLayout limbs n L)
    (points : Fin n → Bls) (generators : Bls × Bls) : RetainedEphPointRows Bls Tom limbs reps :=
  { rows with blsCommitment := fun j => points (layout.position j), generators := generators }

/-- This constructor discharges the original signed-index lookup from
the decoded BBS words. No independent per-limb equality is required. -/
theorem RetainedEphPointRows.fromRegisteredCredential_limbView {Bls Tom : Type} {limbs n L u reps : Nat}
    (rows : RetainedEphPointRows Bls Tom limbs reps) (layout : RequestLayout limbs n L)
    (words : CD5SourceWords Bls u n) (generators : Bls × Bls)
    (ordered : ((List.ofFn layout.indexes).map Fin.val).Pairwise (· < ·)) (j : Fin limbs) :
    (List.ofFn words.commitments)[((List.ofFn layout.indexes).map Fin.val).idxOf
      (layout.limbsSignedIndex j).val]? = some
      ((rows.fromRegisteredCredential layout words.commitments generators).blsCommitment j) := by
  rw [layout.idxOf_signed ordered j]
  simp [fromRegisteredCredential]

end DeviceBinding.AcceptedTranscript
#print axioms DeviceBinding.AcceptedTranscript.sourceLimbReads_registered
#print axioms DeviceBinding.AcceptedTranscript.RetainedEphPointRows.fromRegisteredCredential_limbView

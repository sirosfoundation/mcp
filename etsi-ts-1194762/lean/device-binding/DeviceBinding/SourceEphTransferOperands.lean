-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredCurveSuite

namespace DeviceBinding.AcceptedTranscript

namespace SocketTransferInputs

variable {Bls Tom NativeTom : Type} {limbs reps : Nat}

/-- The two E1 expressions recorded by the source transfer loop. The flattened
row selects its limb commitment and its own announcement and response. -/
def e1Operands (raw : SocketTransferInputs Bls Tom limbs reps)
    (bls : BlsTransferInterpretation Bls) (i : Fin (limbs * reps)) : EphEquality Bls :=
  let j := (finProdFinEquiv (m := limbs) (n := reps)).symm i
  let statement := raw.statement j.1 j.2
  let response := raw.response i
  (bls.add (bls.mul raw.y0 response.z) (bls.mul raw.y1 response.s1),
    bls.add statement.K1 (bls.mul statement.D response.c))

theorem e1Operands_at (raw : SocketTransferInputs Bls Tom limbs reps)
    (bls : BlsTransferInterpretation Bls) (j : Fin limbs) (k : Fin reps) :
    raw.e1Operands bls (finProdFinEquiv (j, k)) =
      let i := finProdFinEquiv (j, k)
      let response := raw.response i
      (bls.add (bls.mul raw.y0 response.z) (bls.mul raw.y1 response.s1),
        bls.add (raw.first i).1 (bls.mul (raw.blsCommitment j) response.c)) := by
  simp only [e1Operands, Equiv.symm_apply_apply, statement]

/-- Decoded inputs to the E1 expression, with generators from registration,
the commitment from the selected limb, and the announcement and integers
from their original flattened row. -/
structure E1Agreement (bls : BlsTransferInterpretation Bls)
    (raw : SocketTransferInputs Bls Tom limbs reps)
    (native : SocketTransferInputs BlsG1 NativeTom limbs reps) : Prop where
  y0 : bls.point raw.y0 = native.y0
  y1 : bls.point raw.y1 = native.y1
  limb : ∀ j, bls.point (raw.blsCommitment j) = native.blsCommitment j
  first : ∀ i, bls.point (raw.first i).1 = (native.first i).1
  response : ∀ i, let a := raw.response i; let b := native.response i
    a.z = b.z ∧ a.s1 = b.s1 ∧ a.c = b.c

theorem E1Agreement.map_operands {bls : BlsTransferInterpretation Bls}
    {raw : SocketTransferInputs Bls Tom limbs reps}
    {native : SocketTransferInputs BlsG1 NativeTom limbs reps}
    (decoded : E1Agreement bls raw native) (i : Fin (limbs * reps)) :
    Prod.map bls.point bls.point (raw.e1Operands bls i) =
      native.e1Operands RegisteredCurveSuite.eph.bls i := by
  obtain ⟨⟨j, k⟩, rfl⟩ := (finProdFinEquiv (m := limbs) (n := reps)).surjective i
  rw [e1Operands_at, e1Operands_at]
  obtain ⟨hz, hs1, hc⟩ := decoded.response (finProdFinEquiv (j, k))
  simp only [Prod.map, bls.pointAdd, bls.pointMul, decoded.y0, decoded.y1,
    decoded.limb, decoded.first, hz, hs1, hc]
  rfl

end SocketTransferInputs

variable {Bls Tom : Type} {limbs coreCount L : Nat} {r : BbsEphRequest limbs coreCount L}

theorem SourceEphPrepared.transfer_bls_eq_e1Operands
    (prepared : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (i : Fin (limbs * r.transfer.reps)) :
    ((prepared.comparisons (r := r) bls tom).transfer i).bls =
      (prepared.transferInputs (r := r)).e1Operands bls i := by
  obtain ⟨⟨j, k⟩, rfl⟩ := (finProdFinEquiv (m := limbs) (n := r.transfer.reps)).surjective i
  simp only [SourceEphPrepared.comparisons, Equiv.symm_apply_apply,
    BlsTransferInterpretation.transferComparisons, SocketTransferInputs.e1Operands]

/-- Supply the BLS member of comparison agreement from the original E1
operand recipe and a single fixed interpretation of the source primitives. -/
theorem SourceEphPrepared.registered_transfer_bls_operands
    (prepared : SourceEphPrepared BlsG1 TomSource.Point limbs r.transfer.reps)
    (model : CD7RecomputeInterpretation Bls) (tomPoint : Tom → TomSource.Point)
    (raw : SocketTransferInputs Bls Tom limbs r.transfer.reps)
    (rows : EphSourceComparisons Bls Tom limbs r.transfer.reps)
    (recorded : ∀ i, (rows.transfer i).bls = raw.e1Operands model.toBlsTransferInterpretation i)
    (decoded : SocketTransferInputs.E1Agreement model.toBlsTransferInterpretation raw
      (prepared.transferInputs (r := r))) :
    ∀ i, ((rows.map model.point tomPoint).transfer i).bls =
      ((prepared.comparisons (r := r) RegisteredCurveSuite.eph.bls
        RegisteredCurveSuite.eph.tom).transfer i).bls := by
  intro i
  rw [prepared.transfer_bls_eq_e1Operands]
  change Prod.map model.point model.point (rows.transfer i).bls =
    (prepared.transferInputs (r := r)).e1Operands RegisteredCurveSuite.eph.bls i
  rw [recorded i]
  exact decoded.map_operands i

end DeviceBinding.AcceptedTranscript

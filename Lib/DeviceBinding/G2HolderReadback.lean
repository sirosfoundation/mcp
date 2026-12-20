-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2BbsWords
import DeviceBinding.G2IssuedVector
import DeviceBinding.G2BbsAbort
import DeviceBinding.G2RegisteredWire

/-! # The CD-5 writer and the enrolled private openings for the four-entry holder -/

namespace DeviceBinding.AcceptedTranscript.G2

open Socket BbsVectorPrivacy
set_option maxRecDepth 8000
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {L N U : Nat}

def portResponses (proof : Agm.Bbs.Proof BLSScalar) : Masks BLSScalar U N :=
  ⟨proof.ehat, proof.r1hat, proof.r3hat, fun i => proof.mhat.getD i.val 0, fun j => proof.shat.getD j.val 0⟩

/-- Re-encode the actual result using its public proof fields alone. The auxiliary
announcements of the sigma protocol are reconstructed by the verifier. -/
def packBbs (U : Nat) (s : BbsPortStatement L N) (proof : Agm.Bbs.Proof BLSScalar) : BbsProofWords U N :=
  bbsWords s.commitments ⟨s.Abar,s.Bbar,s.D,0,0,fun _ => 0⟩ proof.c (portResponses proof)

/-- Every concrete proof accepted by the BBS entry round-trips through the CD-5
writer. The hypothesized check here is discharged by honestCoreAccepts. -/
theorem packBbs_correct (req : BbsPortRequest L N) (s : BbsPortStatement L N)
    (v : Statement BLSScalar BlsG1 BlsG2 U N) (layout : BbsLayout req s v)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT) (proof : Agm.Bbs.Proof BLSScalar)
    (answer : Nat) (ok : (bbsPortFs req pd).accepts s proof answer = true) :
    (packBbs U s proof).Canonical ∧ (packBbs U s proof).nativeProof = proof := by
  have check : Agm.Bbs.checks pd (s.native req) proof = true := by
    change (Agm.Bbs.checks pd (s.native req) proof && decide (proof.c.val = answer)) = true at ok
    exact (Bool.and_eq_true_iff.mp ok).1
  simp only [Agm.Bbs.checks, decide_eq_true_eq] at check
  obtain ⟨_,_,_,_,_,hc,hm,_,hs,_,ha,hb,hd,hC,he,h1,h3,hM,hS,_⟩ := check
  have sizeM : proof.mhat.length = U := by simpa only [layout.enumeration, List.length_ofFn] using hm
  have sizeS : proof.shat.length = N := by simpa [BbsPortStatement.native] using hs
  let a : Announcements BlsG1 N := ⟨s.Abar,s.Bbar,s.D,0,0,fun _ => 0⟩
  let z : Masks BLSScalar U N := portResponses proof
  have valid : ValidResponse v a proof.c z := by
    refine ⟨ha,hb,hd,?_,hc,he,h1,h3,?_,?_⟩
    · intro i
      rw [← layout.commitments]
      exact hC _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro i
      apply hM
      change proof.mhat.getD i.val 0 ∈ proof.mhat
      rw [Agm.getD_lt _ _ _ (by simp [sizeM])]
      apply List.getElem_mem
    · intro i
      apply hS
      change proof.shat.getD i.val 0 ∈ proof.shat
      rw [Agm.getD_lt _ _ _ (by simp [sizeS])]
      apply List.getElem_mem
  constructor
  · change (bbsWords s.commitments a proof.c z).Canonical
    rw [layout.commitments]
    exact bbsWords_canonical v a proof.c z valid
  · rw [packBbs, bbsWords_native]
    cases proof with
    | mk e r1 r3 ms ss c =>
      unfold responseProof portResponses
      congr 1
      · apply List.ext_getElem (by simpa using sizeM.symm)
        intro i hi hj
        simp [List.getElem?_eq_getElem hj]
      · apply List.ext_getElem (by simpa using sizeS.symm)
        intro i hi hj
        simp [List.getElem?_eq_getElem hj]

/-- Use the private opening of each *selected original commitment* as the
device witness. The same constructor also handles positions reused by other slots. -/
def enrolledWitness {cfg : TransferConfig} (C : SharedBitLocalPrivacy.Context BlsG1 TomPoint cfg)
    (core : CoreOpenings L N) (position : Fin C.stmt.commitments.length → Fin N)
    (d : P256Scalar) : SharedBitLocalPrivacy.Witness C :=
  ⟨fun j => (core.opening (position j)).1.val, fun j => (core.opening (position j)).2,d⟩

theorem enrolledWitness_admitted {cfg : TransferConfig} (C : SharedBitLocalPrivacy.Context BlsG1 TomPoint cfg)
    (core : CoreOpenings L N) (position : Fin C.stmt.commitments.length → Fin N)
    (d : P256Scalar) (hd : d ≠ 0)
    (enrollment : DeviceEnrollment cfg.bx (d • p256Generator))
    (limbs : List.ofFn (fun j => (core.opening (position j)).1.val) = enrollment.issuedLimbs)
    (wired : ∀ j, C.stmt.commitments.get j = core.points ⟨C.Y0,C.Y1⟩ (position j))
    (hY : ∃ f : BLSScalar, C.Y0 = f • C.Y1) (hT : ∃ f : TomScalar, C.GT = f • C.HT) :
    SharedBitLocalPrivacy.Admitted C (enrolledWitness C core position d) := by
  apply SharedBitLocalPrivacy.admitted_of_enrollment C _ hd enrollment limbs _ hY hT
  intro j
  rw [wired j]
  simp [CoreOpenings.points, enrolledWitness]

end DeviceBinding.AcceptedTranscript.G2

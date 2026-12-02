-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.ParsedVerifier
public import Mathlib.Data.Fin.Tuple.Basic

/-! # The ordered family of transfer openings

Each limb uses the first repetition whose challenges differ. This is a finite
search on the two challenge vectors. The extracted BLS openings always open the
original public commitments. Issuance supplies the limb bounds for the same
integers to open the corresponding Tom-256 commitments.
-/

@[expose] public section

namespace DeviceBinding

variable {profile : Profile} {limbs reps bits : Nat}
  {words words' : ChallengeWords profile limbs reps bits}

def transferForkIndex (forks : TransferForks words words') (j : Fin limbs) : Fin reps :=
  Fin.find (fun i => words.transfer j i ≠ words'.transfer j i) (forks j)

theorem transferForkIndex_spec (forks : TransferForks words words') (j : Fin limbs) :
    words.transfer j (transferForkIndex forks j) ≠ words'.transfer j (transferForkIndex forks j) :=
  Fin.find_spec (forks j)

def transferLimbExtract (forks : TransferForks words words') (reply reply' : DeviceResponses limbs reps)
    (j : Fin limbs) : TransferOpenings :=
  let i := transferForkIndex forks j
  extractTransfer ((reply.transfer j i).response (words.transfer j i).val)
    ((reply'.transfer j i).response (words'.transfer j i).val)

def transferFamily (forks : TransferForks words words') (reply reply' : DeviceResponses limbs reps) :
    List TransferOpenings :=
  List.ofFn (transferLimbExtract forks reply reply')

def TransferOpenings.blsPair (o : TransferOpenings) : BLSScalar × BLSScalar :=
  (o.blsMessage, o.blsOpening)

def TransferOpenings.tomLimb (o : TransferOpenings) : Nat × TomScalar :=
  (o.blsMessage.val, o.tomOpening)

theorem transferFamily_values_agree (os : List TransferOpenings) :
    (os.map TransferOpenings.tomLimb).map Prod.fst =
      (os.map TransferOpenings.blsPair).map (fun op => op.1.val) := by
  simp only [List.map_map]
  rfl

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]
  {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
  {Y0 Y1 : G1} {GT HT : Tom} {cfg : TransferConfig} {stmt : PublicStatement G1}
  {first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps}
  {c c' : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc}
  {a b : DeviceResponses stmt.commitments.length cfg.reps}

theorem transferFamily_blsOpens
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (hb : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c' b)
    (forks : TransferForks c c') :
    List.Forall₂ (fun D (o : BLSScalar × BLSScalar) => D = o.1 • Y0 + o.2 • Y1)
      stmt.commitments ((transferFamily forks a b).map TransferOpenings.blsPair) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [transferFamily], ?_⟩
  intro index hIndex _
  let j : Fin stmt.commitments.length := ⟨index, hIndex⟩
  let i := transferForkIndex forks j
  have hne : (c.transfer j i).val ≠ (c'.transfer j i).val :=
    fun h => transferForkIndex_spec forks j (Fin.ext h)
  have h := (transferExtract blsOrder_prime tomOrder_prime ha.validTransferConfig
    (ha.transferChecks j i) (hb.transferChecks j i) hne).1
  simpa only [transferFamily, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn,
    TransferOpenings.blsPair, transferLimbExtract, DeviceAnnouncements.transferStatement] using h

theorem transferFamily_tomOpens
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (hb : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c' b)
    (forks : TransferForks c c')
    (hiss : IsDeviceEncoding stmt.limbBits
      (((transferFamily forks a b).map TransferOpenings.blsPair).map fun op => op.1.val)) :
    List.Forall₂ (fun T (o : Nat × TomScalar) => T = tomCommit GT HT ((o.1 : TomScalar), o.2))
      first.limbCommitments ((transferFamily forks a b).map TransferOpenings.tomLimb) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [DeviceAnnouncements.limbCommitments, transferFamily], ?_⟩
  intro index hIndex _
  have hIndex' : index < stmt.commitments.length := by simpa [DeviceAnnouncements.limbCommitments] using hIndex
  let j : Fin stmt.commitments.length := ⟨index, hIndex'⟩
  let i := transferForkIndex forks j
  have hne : (c.transfer j i).val ≠ (c'.transfer j i).val :=
    fun h => transferForkIndex_spec forks j (Fin.ext h)
  have hm : (transferLimbExtract forks a b j).blsMessage.val ∈
      (((transferFamily forks a b).map TransferOpenings.blsPair).map fun op => op.1.val) := by
    simp only [transferFamily, List.map_ofFn]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  have hLimb : (transferLimbExtract forks a b j).blsMessage.val < 2 ^ cfg.bx := by
    rw [ha.bitsFromRequest]
    exact hiss.2.2.1 _ hm
  have h := (transferExtract_sameLimb blsOrder_prime tomOrder_prime ha.validTransferConfig
    (ha.transferChecks j i) (hb.transferChecks j i) hne hLimb).2
  simpa only [DeviceAnnouncements.limbCommitments, transferFamily, List.get_eq_getElem,
    List.getElem_map, List.getElem_ofFn, TransferOpenings.tomLimb, transferLimbExtract, tomCommit_apply,
    DeviceAnnouncements.transferStatement] using h

end DeviceBinding

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SignatureSaltPrivacy
import DeviceBinding.TransferPrivacy

/-! # The signature and transfer projection of the shared-bit profile

The public view retains the freshly blinded Tom limb commitments, the
successful salt and ECDSA point, and the first-message trace of all attempted
transfer sets. The fixed challenge tape may depend on the public data used
before transfer selection. This file does not derive this tape from
Fiat–Shamir lookups at the transfer announcements.
-/

namespace DeviceBinding

open OracleComp OracleSpec ENNReal MeasureTheory

private abbrev TomLimbCommitments (limbs : Nat) (Tom : Type) := Fin limbs → Tom

/-- The modeled shared-bit projection retains transfer failure traces and
signature cap exhaustion. A signature success includes the transfer view
even when all transfer sets fail. -/
abbrev SharedBitSignatureTransferView (limbs : Nat) (G1 Tom : Type) :=
  TomLimbCommitments limbs Tom × Option (DeviceSignatureSalt × P256Point × TransferSelectionView G1 Tom)

/-- The fixed tape is allowed to be selected after public `T`, `nh` and `K`. -/
abbrev SharedBitTransferSource (limbs : Nat) (Tom : Type) (cfg : TransferConfig) :=
  TomLimbCommitments limbs Tom → DeviceSignatureSalt → P256Point →
    List (ChallengeWords .sharedBit limbs cfg.reps cfg.bc)

private def attachTransfer {G1 Tom : Type}
    (signature : ProbComp (Option (DeviceSignatureSalt × P256Point)))
    (select : DeviceSignatureSalt → P256Point → ProbComp (TransferSelectionView G1 Tom)) :
    ProbComp (Option (DeviceSignatureSalt × P256Point × TransferSelectionView G1 Tom)) :=
  signature >>= fun
    | none => pure none
    | some (salt, K) => (fun body => some (salt, K, body)) <$> select salt K

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom] {cfg : TransferConfig}

private noncomputable def realTransfer (Y0 Y1 : G1) (GT HT : Tom) (stmt : PublicStatement G1)
    (m : Fin stmt.commitments.length → Nat) (s : Fin stmt.commitments.length → BLSScalar)
    (rho : Fin stmt.commitments.length → TomScalar)
    (cs : List (ChallengeWords .sharedBit stmt.commitments.length cfg.reps cfg.bc)) :
    ProbComp (TransferSelectionView G1 Tom) :=
  transferSetSelect
    (fun i c => let j := (finProdFinEquiv.symm i).1
      transferObservedReal cfg Y0 Y1 GT HT (m j) (s j) (rho j) c.val) (sharedBitTransferTape cs)

private noncomputable def simulatedTransfer (Y0 Y1 : G1) (GT HT : Tom) (stmt : PublicStatement G1)
    (T : TomLimbCommitments stmt.commitments.length Tom)
    (cs : List (ChallengeWords .sharedBit stmt.commitments.length cfg.reps cfg.bc)) :
    ProbComp (TransferSelectionView G1 Tom) :=
  transferSetSelect
    (fun i c => let j := (finProdFinEquiv.symm i).1
      transferObservedSim cfg Y0 Y1 GT HT (stmt.commitments.get j) (T j) c.val) (sharedBitTransferTape cs)

/-- The public signature and transfer projection of the real shared-bit
procedure under a fixed transfer challenge source. -/
noncomputable def sharedBitSignatureTransferReal (Y0 Y1 : G1) (GT HT : Tom) (stmt : PublicStatement G1)
    (m : Fin stmt.commitments.length → Nat) (s : Fin stmt.commitments.length → BLSScalar)
    (d : P256Scalar) (cap : Nat)
    (message : TomLimbCommitments stmt.commitments.length Tom → DeviceSignatureSalt → ByteArray)
    (digest : ByteArray → BindingDigest) (challenges : SharedBitTransferSource stmt.commitments.length Tom cfg) :
    ProbComp (SharedBitSignatureTransferView stmt.commitments.length G1 Tom) := do
  let rho ← $ᵗ (Fin stmt.commitments.length → TomScalar)
  let T := fun j => (m j : TomScalar) • GT + rho j • HT
  let signature := cappedDeviceSignature (saltedSignatureAttempt (deviceSignaturePointAttempt d) (message T) digest) cap
  (T, ·) <$> attachTransfer signature (fun salt K => realTransfer Y0 Y1 GT HT stmt m s rho (challenges T salt K))

private noncomputable def simulatedAt (Y0 Y1 : G1) (GT HT : Tom) (stmt : PublicStatement G1)
    (message : TomLimbCommitments stmt.commitments.length Tom → DeviceSignatureSalt → ByteArray)
    (digest : ByteArray → BindingDigest) (challenges : SharedBitTransferSource stmt.commitments.length Tom cfg)
    (attempt : P256Scalar → ProbComp (Option P256Point)) (cap : Nat)
    (T : TomLimbCommitments stmt.commitments.length Tom) :
    ProbComp (SharedBitSignatureTransferView stmt.commitments.length G1 Tom) :=
  let signature := cappedDeviceSignature (saltedSignatureAttempt attempt (message T) digest) cap
  (T, ·) <$> attachTransfer signature (fun salt K => simulatedTransfer Y0 Y1 GT HT stmt T (challenges T salt K))

/-- The projected simulator uses the public commitments, public message
constructor and public challenge source. It needs no device secret, limb
values, or commitment openings. -/
noncomputable def sharedBitSignatureTransferSim (Y0 Y1 : G1) (GT HT : Tom) (stmt : PublicStatement G1)
    (cap : Nat) (message : TomLimbCommitments stmt.commitments.length Tom → DeviceSignatureSalt → ByteArray)
    (digest : ByteArray → BindingDigest) (challenges : SharedBitTransferSource stmt.commitments.length Tom cfg) :
    ProbComp (SharedBitSignatureTransferView stmt.commitments.length G1 Tom) := do
  let rho ← $ᵗ (Fin stmt.commitments.length → TomScalar)
  simulatedAt Y0 Y1 GT HT stmt message digest challenges idealDeviceSignaturePointAttempt cap (fun j => rho j • HT)

/-- Public T, salt, exact K and all entered transfer announcements have a
key-independent joint simulator, up to the signature-stage retry loss. The
proof conditions on a fixed digest and pre-specified transfer challenge source
and allows that source to read the public T, salt and K. -/
theorem sharedBitSignatureTransfer_tv (Y0 Y1 : G1) (GT HT : Tom) (stmt : PublicStatement G1)
    (m : Fin stmt.commitments.length → Nat) (s : Fin stmt.commitments.length → BLSScalar)
    {d : P256Scalar} (hd : d ≠ 0) (cap : Nat)
    (message : TomLimbCommitments stmt.commitments.length Tom → DeviceSignatureSalt → ByteArray)
    (digest : ByteArray → BindingDigest) (challenges : SharedBitTransferSource stmt.commitments.length Tom cfg)
    (hm : ∀ j, m j < 2 ^ cfg.bx)
    (hD : ∀ j, stmt.commitments.get j = (m j : BLSScalar) • Y0 + s j • Y1)
    (hY : ∃ f : BLSScalar, Y0 = f • Y1) (hG : ∃ f : TomScalar, GT = f • HT) :
    letI : MeasurableSpace (SharedBitSignatureTransferView stmt.commitments.length G1 Tom) := ⊤
    measureETVDist (sharedBitSignatureTransferReal Y0 Y1 GT HT stmt m s d cap message digest challenges)
      (sharedBitSignatureTransferSim Y0 Y1 GT HT stmt cap message digest challenges) ≤
      cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) := by
  let : MeasurableSpace (SharedBitSignatureTransferView stmt.commitments.length G1 Tom) := ⊤
  let : MeasurableSpace (Option (DeviceSignatureSalt × P256Point × TransferSelectionView G1 Tom)) := ⊤
  let : MeasurableSpace (Option (DeviceSignatureSalt × P256Point)) := ⊤
  let : MeasurableSpace (Fin stmt.commitments.length → TomScalar) := ⊤
  let random := ($ᵗ (Fin stmt.commitments.length → TomScalar))
  let Treal (rho : Fin stmt.commitments.length → TomScalar) := fun j => (m j : TomScalar) • GT + rho j • HT
  let hybrid (attempt : P256Scalar → ProbComp (Option P256Point)) :=
    random >>= fun rho => simulatedAt Y0 Y1 GT HT stmt message digest challenges attempt cap (Treal rho)
  have hreal : sharedBitSignatureTransferReal Y0 Y1 GT HT stmt m s d cap message digest challenges =ᵈ
      hybrid (deviceSignaturePointAttempt d) := by
    unfold sharedBitSignatureTransferReal hybrid
    refine EvalDistEq.rfl.bind fun rho => EvalDistEq.map ?_ _
    unfold attachTransfer
    refine EvalDistEq.rfl.bind fun result => ?_
    rcases result with _ | ⟨salt, K⟩
    · exact EvalDistEq.rfl
    · exact (sharedBitTransferSelection_eq Y0 Y1 GT HT stmt (Treal rho) m s rho hm hD
        (fun _ => rfl) hY hG (challenges (Treal rho) salt K)).map _
  have hideal : hybrid idealDeviceSignaturePointAttempt =ᵈ
      sharedBitSignatureTransferSim Y0 Y1 GT HT stmt cap message digest challenges := by
    obtain ⟨g, hg⟩ := hG
    let shift : Equiv.Perm (Fin stmt.commitments.length → TomScalar) :=
      Equiv.addRight (fun j => (m j : TomScalar) * g)
    have he := (SampleableType.map_uniformSample_evalDistEq_of_bijective shift.bijective).bind_left
      (fun r => simulatedAt Y0 Y1 GT HT stmt message digest challenges idealDeviceSignaturePointAttempt cap
        (fun j => r j • HT))
    rw [bind_map_left] at he
    convert he using 2
    funext rho
    congr 1
    funext j
    change (m j : TomScalar) • GT + rho j • HT = (rho j + (m j : TomScalar) * g) • HT
    rw [hg, add_smul, mul_smul, add_comm]
    rfl
  rw [Socket.measureETVDist_congr hreal hideal.symm]
  unfold hybrid
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete
    (fun _ => cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞))) (ae_of_all _ fun rho => ?_)).trans ?_
  · unfold simulatedAt attachTransfer
    refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans
      ((measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_)
    exact cappedDeviceSignaturePoint_tv hd (message (Treal rho)) digest cap
  · rw [lintegral_const]
    exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

end DeviceBinding

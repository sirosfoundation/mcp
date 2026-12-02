-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.Fold
public import DeviceBinding.Link
public import DeviceBinding.OnCurve
public import DeviceBinding.Signature
public import DeviceBinding.Statement
public import Mathlib.Data.List.OfFn

/-! # The parsed non-batched device verifier (A.7.2.11.1)

The statement contains the ordered BBS view and the actual device message bytes.
It is supplied by the envelope and the tagged message construction of A.7.2.6.
The proof parser supplies the common announcements and canonical response scalars.
The challenge words are the answers derived from the binding digest in A.7.2.8,
and the proof octets themselves contain only the responses and public data.
The byte parser and tagged hash calls are modeled on the ACL2 side. This typed
predicate makes their output interface to the group equations explicit.
-/

@[expose] public section

namespace DeviceBinding

structure TransferPayload where
  z : Nat
  s1 : BLSScalar
  s2 : TomScalar

def TransferPayload.response (payload : TransferPayload) (challenge : Nat) : TransferResponse :=
  ⟨challenge, payload.z, payload.s1, payload.s2⟩

structure DeviceAnnouncements (G1 Tom : Type) (limbs reps : Nat) where
  noncePoint : P256Point
  tom : Fin limbs → Tom
  transferG1 : Fin limbs → Fin reps → G1
  transferTom : Fin limbs → Fin reps → Tom
  onCurve : OnCurve.First Tom
  linkedPoint : Tom × Tom
  link : PAAnnouncement Tom
  sm : SMRound → SMFirst Tom

structure DeviceResponses (limbs reps : Nat) where
  transfer : Fin limbs → Fin reps → TransferPayload
  onCurve : Fin 8 → TomScalar
  link : PAResponse TomScalar
  sm : SMRound → SMResponse TomScalar

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]

def DeviceAnnouncements.limbCommitments {limbs reps : Nat}
    (first : DeviceAnnouncements G1 Tom limbs reps) : List Tom := List.ofFn first.tom

def DeviceAnnouncements.transferStatement {limbs reps : Nat}
    (first : DeviceAnnouncements G1 Tom limbs reps) (D : G1) (j : Fin limbs) (i : Fin reps) :
    TransferStatement G1 Tom := ⟨D, first.tom j, first.transferG1 j i, first.transferTom j i⟩

/-- The verifier's H_pt is computed from its message representative and nonce point. -/
noncomputable def deviceH (order : ∀ Q : P256Point, p256Order • Q = 0)
    (h : P256Scalar) (K : P256Point) : P256Point :=
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  (h / p256XModOrder K) • p256Generator

/-- Parsed request and local equations of non-batched EcdsaPopVerify. -/
structure ParsedDeviceVerify (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (Y0 Y1 : G1) (GT HT : Tom) (cfg : TransferConfig)
    (stmt : PublicStatement G1) {profile : Profile}
    (first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps)
    (words : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc)
    (reply : DeviceResponses stmt.commitments.length cfg.reps) : Prop where
  bitsFromRequest : cfg.bx = stmt.limbBits
  bitsAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128
  validTransferConfig : cfg.Valid
  viewCount : stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx)
  noncePointFinite : first.noncePoint ≠ 0
  messageHashNonzero : messageHash stmt.message ≠ 0
  nonceXNonzero : p256XModOrder first.noncePoint ≠ 0
  linkCheck : PAVerify GT HT
    (linkCommitments (foldTom cfg.bx first.limbCommitments)
      (tomCommitPoint GT HT
        (p256Coordinates (deviceH order (messageHash stmt.message) first.noncePoint)) (0, 0))
      first.linkedPoint) first.link (fieldChallenge words.link : TomScalar) reply.link
  transferChecks : ∀ j i, TransferVerify cfg Y0 Y1 GT HT
    (first.transferStatement (stmt.commitments.get j) j i)
    ((reply.transfer j i).response (words.transfer j i).val)
  onCurveCheck : OnCurve.Verify GT HT (foldTom cfg.bx first.limbCommitments).1
    (foldTom cfg.bx first.limbCommitments).2 p256B first.onCurve
    (fieldChallenge words.onCurve : TomScalar) reply.onCurve
  smChecks : ∀ i,
    let _ : Module P256Scalar P256Point := p256ScalarModule order
    SMRoundVerify (N := P256Scalar) GT HT p256Coordinates first.noncePoint first.linkedPoint
      (first.sm i) (words.smBit i).toNat (paChallenge words i : TomScalar) (reply.sm i)

theorem fieldChallenge_lt_tomOrder (w : FieldWord) : fieldChallenge w < tomOrder :=
  Nat.mod_lt _ (by decide : 0 < coordinatePrime)

theorem paChallenge_lt_tomOrder {profile : Profile} {limbs reps bits : Nat}
    (words : ChallengeWords profile limbs reps bits) (i : SMRound) : paChallenge words i < tomOrder := by
  cases profile with
  | sharedBit => cases h : words.smBit i <;> simp only [paChallenge, h, Bool.false_eq_true,
      ↓reduceIte] <;> decide
  | separatePA => exact fieldChallenge_lt_tomOrder (words.pa i)

theorem tomCast_ne_of_lt {a b : Nat} (ha : a < tomOrder) (hb : b < tomOrder) (hne : a ≠ b) :
    (a : TomScalar) ≠ (b : TomScalar) := by
  intro h
  exact hne (by simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h)

end DeviceBinding

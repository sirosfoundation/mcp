-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FixedBbsSource
import DeviceBinding.TomSourceArithmetic

namespace DeviceBinding.AcceptedTranscript.RegisteredCurveSuite

noncomputable def arithmetic : CD7RecomputeInterpretation BlsG1 where
  add := (· + ·)
  mul p n := (n : BLSScalar) • p
  point := id
  pointAdd _ _ := rfl
  pointMul _ _ := rfl
  identity := 0
  neg := Neg.neg
  pointIdentity := rfl
  pointNeg _ := rfl

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
variable (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)

/-- The suite boundary takes the registered bilinear map as a parameter.
The product of two source pairing outputs is addition in the target group. -/
noncomputable def pairing : BlsPairingInterpretation BlsG1 BlsG2 GT GT where
  g1 := id
  g2 := id
  gt := id
  g2Neg := Neg.neg
  sourceBP2 := bp2
  gtMul := (· + ·)
  gtIdentity := 0
  sourcePair p q := pair p q
  pair := pair
  mapNeg _ := rfl
  mapMul _ _ := rfl
  mapIdentity := rfl
  mapPair _ _ := rfl

variable {L : Nat}

noncomputable def suite (sig : Socket.SigGens BlsG1 L) (ped : Socket.PedGens BlsG1) :
    FixedSourceBbsSuite BlsG1 BlsG2 GT GT L where
  arithmetic := arithmetic
  pairing := pairing pair bp2
  sameE1 := rfl
  e1Octets := serializeG1
  e2Octets p := octets (encodeBlsG2Point p.val)
  e1Codec _ := rfl
  e1Nonidentity _ h := fun hz => h (Subtype.ext hz)
  e2Codec _ := rfl
  signatureGenerators := sig
  commitmentGenerators := ped

/-- Registration for this suite follows from the actual issuer wire. The
generators are taken directly from the registered layout in their original order. -/
theorem registered {limbs count : Nat} (base : BbsEphRequest limbs count L) (issuer : BlsG2)
    (key : octets (encodeBlsG2Point issuer.val) = base.scope.issuerKey) :
    (suite pair bp2 base.generators base.pedersen).Registered base issuer :=
  ⟨key, rfl, rfl⟩

noncomputable def eph : EphSourcePrimitiveInterpretation BlsG1 TomSource.Point :=
  TomSource.eph arithmetic.toBlsTransferInterpretation (fun p => encodeBlsG1Point p.val) (fun _ => rfl)

theorem limbModel : eph.bls.point = arithmetic.point := rfl

end DeviceBinding.AcceptedTranscript.RegisteredCurveSuite

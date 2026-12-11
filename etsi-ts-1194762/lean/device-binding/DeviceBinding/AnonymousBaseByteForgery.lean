-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousMultiUserPhysicalScan
import DeviceBinding.AnonymousFiniteReplayPlan

/-! Submit the retained message in the native original byte namespace.
Attribution continues to refer to its original logical bytes. Only the
ordinary challenger's submitted copy is translated; all actual logs are used. -/
namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot ENNReal
open SharedShaReplay.AuxiliaryCommon
open DigestSigning
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {honest limbs L coreCount : Nat} {G1 Tom Out : Type}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {cfg : TransferConfig} {I : Issuer BLSScalar G1 L} {profile : Profile}
variable (pg : PedGens G1) (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg) (valid : cfg.Valid)

def baseAcceptance (a : RetainedAcceptance G1 L limbs) : RetainedAcceptance G1 L limbs :=
  {a with view := {a.view with target := {a.view.target with message := replayAddress 0 a.view.target.message}}}

omit [AddCommGroup G1] [Module BLSScalar G1] in
theorem baseAcceptance_fits (a : RetainedAcceptance G1 L limbs) (Q : P256Point)
    (sig : Signing.Signature P256Scalar) :
    (baseAcceptance a).SignatureFits Q sig ↔ a.SignatureFits Q sig := Iff.rfl

def basePair {reps : Nat} (pair : PhysicalPair G1 Out L limbs reps) : PhysicalPair G1 Out L limbs reps :=
  {pair with accepted := baseAcceptance pair.accepted}

def basePairProducer {reps : Nat} (produce : PairProducer honest G1 Out L limbs reps) :
    PairProducer honest G1 Out L limbs reps := fun pub => Option.map basePair <$> produce pub

/-- After all replay calls, a fitting candidate fresh in the *true per-key
physical log* makes the ordinary scan succeed. No inverse translation of the
other messages or individually chosen target account is required. -/
theorem baseScan_complete (pub : Fin honest → PublicKey) (pair : PhysicalPair G1 Out L limbs cfg.reps)
    (history : Logs honest) (who : Fin honest) (sig : Signing.Signature P256Scalar)
    (extracted : (ShakeFork.registeredSearch (profile := profile) pg v valid (pub who).val pair.original pair.sibling).1 = some sig)
    (fits : pair.accepted.SignatureFits (pub who).val sig)
    (fresh : Signing.Fresh (history who) (replayAddress 0 pair.accepted.view.target.message) sig) :
    (physicalForgery (profile := profile) pg v valid pub (basePair pair).accepted
      (basePair pair).original (basePair pair).sibling history).isSome :=
  physicalForgery_complete pg v valid pub _ _ _ history who sig extracted fits fresh

theorem baseScan_advantage (produce : PairProducer honest G1 Out L limbs cfg.reps) :
    Pr{let won ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (scanProgram (profile := profile) pg v valid (basePairProducer produce)) (fun _ => none))}[won = true] =
      advantage (scanClient (profile := profile) pg v valid (basePairProducer produce)) :=
  physicalScan_probability_eq_advantage _ _ _ _

end DeviceBinding.AnonymousEnrollment.MultiUser

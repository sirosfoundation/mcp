-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnScalar

/-! # The exact DATE and pseudonym projection at the two native replies -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 540000
set_option maxRecDepth 8192

open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

open Star
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => registered p
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0)
      (MixedChallenge .sharedBit 4 cfg.reps cfg.bc)) (Setup.Packet (registered p)))
local notation "runPrefix" => HolderPorts.issuancePrefix S (rawMessages d) after e base

local notation "C₃" => scalar p
local notation "Packet₃" => PSDatePm.Packet 6 6 0 1 RawIssuerMessage
local notation "Holder₃" => PSDate.Holder 6 RawIssuerMessage

abbrev PredicateView :=
  PS.Public BlsG2 6 × (Fin 6 → BlsG1) × BindingDigest × PluginNonce × BlsG1 ×
    PSDate.Privacy.RawDate × Pseudonym.Proof BLSScalar 1

/-- All commitments and context fields remain. Only the PS authentication
proof and the device packet are outside this predicate projection. -/
def predicates (o : Packet₃) : PredicateView :=
  (o.issuer,o.commitments,o.digest,o.nonce,o.nym,o.dateProof,o.pmProof)

variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
    (digest : BindingDigest)

def renderPredicates (ω : Fin 3 → FieldWord) : PredicateView :=
  (w.key,PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening,digest,n,
   (C₃).nym w,
   dateProof (C₃).date p.pg ((C₃).toConfig.dateStatement w n digest t.two)
     p.cyclic ((C₃).toConfig.openingAtDate w t.two) t.two.date (scalarAnswer (ω 1)),
   scalarAnswer (ω 2),Pseudonym.responseShift (scalarAnswer (ω 2)) ((C₃).pmOpening w t) t.mask)

theorem predicates_eq (ω : Fin 3 → FieldWord) :
    predicates ((C₃).answer w n digest t p.cyclic ω).1 =
      renderPredicates p n w t digest ω := rfl

end DeviceBinding.PSFour.Typed.Six

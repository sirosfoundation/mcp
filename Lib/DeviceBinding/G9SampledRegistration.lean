-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9FirstAcceptingRecovery

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! # Register the sampled public point and its canonical bytes together

The issuer setup depends on generators, pairing base, schema and the
domain callback. Changing the registered issuer does not change this
setup. Only the public key determines which wallet instance is called. -/

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
  (bp2 : BlsG2)

local notation "Pub" => ConfiguredBbsPublicKey (base.issuerSetup bp2)
local notation "Sec" => ConfiguredBbsSigningKey (base.issuerSetup bp2)

def register (pk : Pub) : BbsEphRequest limbs coreCount L :=
  { base with issuer := pk.point, scope := { base.scope with issuerKey := pk.wire } }

theorem setup_eq (pk : Pub) : (register base bp2 pk).issuerSetup bp2 = base.issuerSetup bp2 := rfl

theorem register_reads (key : Sec) :
    let b := register base bp2 key.publicKey
    b.issuer = key.scalar • bp2 ∧
    b.scope.issuerKey = key.publicKey.wire ∧
    readBlsIssuerKey (bytes b.scope.issuerKey) = some b.issuer ∧
    b.scope.issuerSchema = base.scope.issuerSchema ∧
    (b.issuerSetup bp2).domainAt b.issuer = some key.domain ∧
    (b.issuerSetup bp2).provisionKey key.scalar = some key ∧
    b.layout = base.layout ∧ b.transfer = base.transfer ∧ b.pedersen = base.pedersen :=
  ⟨rfl,rfl,key.publicKey.read_wire,rfl,key.domainRead,
    (base.issuerSetup bp2).provisionKey_of_domain key.scalar key.nonidentity key.domainRead,rfl,rfl,rfl⟩

theorem selected_issuer (date : DateRangePortConfig coreCount)
    (pm : PolynomialPseudonymPortConfig coreCount k) (digest : ByteArray → BindingDigest)
    (pk : Pub) (o : RegisteredWireOutput (register base bp2 pk) date pm digest) :
    o.output.bbs.issuer = pk.point ∧
    o.output.retained.selected.credential.issuerPk = pk.wire := by
  refine ⟨o.output.issuer,?_⟩
  exact o.output.retained.credentialMatch.issuer

end DeviceBinding.AcceptedTranscript.G9.Sampled

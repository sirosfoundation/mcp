-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9SampledSigning
import DeviceBinding.CanonicalKeyAverage

/-! # A genuine nonzero issuer draw with no retry or loss
This instantiation requires a defined domain at every possible nonzero
key. The unrestricted sampled theorem requires only a distribution on
already configured keys. Neither theorem implements a byte-to-key KDF. -/

namespace DeviceBinding.AcceptedTranscript.G9.Sampled
open Socket OracleComp OracleSpec

set_option exponentiation.threshold 1024
variable {L : Nat} (setup : BbsIssuerSetup L)

abbrev NonzeroScalar := {x : BLSScalar // x ≠ 0}

def TotalDomain : Prop :=
  ∀ s : NonzeroScalar, (setup.domainAt (s.val • setup.bp2)).isSome

variable (base_ne : setup.bp2 ≠ 0) (total : TotalDomain setup)

def provision (s : NonzeroScalar) : ConfiguredBbsSigningKey setup where
  scalar := s.val
  nonidentity := fun h => smul_ne_zero s.property base_ne (Subtype.ext h)
  domain := (setup.domainAt (s.val • setup.bp2)).get (total s)
  domainRead := (Option.some_get (total s)).symm

noncomputable def uniformIssuer : ProbComp (ConfiguredBbsSigningKey setup) :=
  provision setup base_ne total <$> Signing.sampleSigningKey BLSScalar

theorem uniform_scalar :
    ConfiguredBbsSigningKey.scalar <$> uniformIssuer setup base_ne total =
      Subtype.val <$> Signing.sampleSigningKey BLSScalar := by
  rw [uniformIssuer,Functor.map_map]
  rfl

theorem uniform_point :
    (fun a => a.publicKey.point) <$> uniformIssuer setup base_ne total =
      (fun x => x.val • setup.bp2) <$> Signing.sampleSigningKey BLSScalar := by
  rw [uniformIssuer,Functor.map_map]
  rfl

theorem provision_eq (s : NonzeroScalar) :
    setup.provisionKey s.val = some (provision setup base_ne total s) :=
  setup.provisionKey_of_domain s.val (provision setup base_ne total s).nonidentity
    (provision setup base_ne total s).domainRead

theorem provision_injective :
    Function.Injective (fun s => (provision setup base_ne total s).publicKey.point) := by
  intro s t same
  exact Subtype.ext (smul_left_injective BLSScalar base_ne same)

end DeviceBinding.AcceptedTranscript.G9.Sampled

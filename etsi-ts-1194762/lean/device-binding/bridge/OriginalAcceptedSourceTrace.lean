-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalAcceptedSourceRead
import DeviceBinding.VerifierReadTrace

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K Bls Tom E2 SourceGT PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable {family : ConfiguredRawFamily base template Nonce K PairingTarget}
variable {configs : List FullEnvelopeCredentialConfig}
variable {fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L}

/-- The selected read of an original accepted source presentation returns
its exact signing target on a joint finite table containing the selected
reader's actual SHA and SHAKE cells. Extra source veto checks can read
additional cells in the same table. -/
theorem OriginalAcceptedSource.reads_original_wire_on_joint_alists
    {binding : family.OriginalSourceBinding (profile := profile) configs fixed}
    {pk : family.issuerModel.PK} {n : Nonce} {raw : ByteArray}
    {table : ByteArray → BindingDigest} {shake : ByteArray → Prefix128} {message : ByteArray}
    (source : OriginalAcceptedSource binding pk n
      (raw, publishedRowsAt (fun input => (fullEnvelopePlan configs base.scope.pluginIds input).getD []) table shake raw)
      table shake message)
    (valid : base.transfer.Valid) (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (setupWord : domain = bbsScalarView
      (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)))
    (joint : VerifierReadAlists)
    (covers : joint.Extends (verifierReadAlists (verifierReadTrace table shake
      (family.originalWireSelectedRead (profile := profile) configs valid pk n raw)))) :
    replayVerifierReadAlists joint (family.originalWireSelectedRead (profile := profile) configs valid pk n raw) =
      some (some message) := by
  rw [replayVerifierReadAlists_trace_of_extends table shake _ joint covers,
    source.reads_original_wire valid domain installed setupWord]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalAcceptedSource

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K Bls Tom E2 SourceGT PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable {family : ConfiguredRawFamily base template Nonce K PairingTarget}
variable {configs : List FullEnvelopeCredentialConfig}
variable {fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L}

/-- Same-table disclosure reads followed by the concrete selected read of
    the original presentation, issuer and nonce. -/
noncomputable def originalWireSelectedRead (family : ConfiguredRawFamily base template Nonce K PairingTarget)
    (configs : List FullEnvelopeCredentialConfig) (valid : base.transfer.Valid)
    (pk : family.issuerModel.PK) (n : Nonce) : ByteArray → OracleComp VerifierReads (Option ByteArray) :=
  readAfterDisclosurePublication
    (fun raw => (fullEnvelopePlan configs base.scope.pluginIds raw).getD [])
    Prod.mk
    (family.concreteDecoratedWireRead (profile := profile) (originalSourceEnvelope base configs)
      (configs.map (·.disclosedIndexes)) valid base.layout.deviceAttribute.bits pk n)

/-- An accepted source trace's original operands and exact retained
    target give a successful read of the original wire on the same
    public tables. The publication rows are the actual SHA replies. -/
theorem OriginalAcceptedSource.reads_original_wire
    {binding : family.OriginalSourceBinding (profile := profile) configs fixed}
    {pk : family.issuerModel.PK} {n : Nonce} {raw : ByteArray}
    {table : ByteArray → BindingDigest} {shake : ByteArray → Prefix128} {message : ByteArray}
    (source : OriginalAcceptedSource binding pk n
      (raw, publishedRowsAt (fun input => (fullEnvelopePlan configs base.scope.pluginIds input).getD []) table shake raw)
      table shake message)
    (valid : base.transfer.Valid) (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (setupWord : domain = bbsScalarView
      (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag))) :
    evalVerifierReads table shake (family.originalWireSelectedRead (profile := profile) configs valid pk n raw) =
      some message := by
  rw [originalWireSelectedRead, evalReadAfterDisclosurePublication]
  obtain ⟨prepared⟩ := source.prepared valid domain installed setupWord
  exact PreparedSelectedSource.reads_target family prepared

/-- Pointwise inclusion for the same wallet output, public tables and
    physical signing log. The full source result may include any extra
    verifier vetoes. Only its accepted exact targets supply source
    projections; rejection needs no source witness. -/
theorem sourceUnsigned_originalWireSelected_of_projection
    {binding : family.OriginalSourceBinding (profile := profile) configs fixed}
    (pk : family.issuerModel.PK) (n : Nonce) (raw : ByteArray)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (log : SigningLog)
    (fullResult : Option ByteArray)
    (projects : ∀ message, fullResult = some message →
      Nonempty (OriginalAcceptedSource binding pk n
        (raw, publishedRowsAt (fun input => (fullEnvelopePlan configs base.scope.pluginIds input).getD [])
          table shake raw) table shake message))
    (valid : base.transfer.Valid) (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (setupWord : domain = bbsScalarView
      (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag))) :
    sourceUnsigned log fullResult = true →
      sourceUnsigned log (evalVerifierReads table shake
        (family.originalWireSelectedRead (profile := profile) configs valid pk n raw)) = true := by
  cases fullResult with
  | none => simp [sourceUnsigned]
  | some message =>
    obtain ⟨source⟩ := projects message rfl
    rw [source.reads_original_wire valid domain installed setupWord]
    exact id

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.OriginalAcceptedSource.reads_original_wire

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.sourceUnsigned_originalWireSelected_of_projection

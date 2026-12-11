-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchRuntimePorts

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {L limbs N : Nat} {r : BbsEphRequest limbs N L}

/-- The fixed deployment disclosure callback is read only at the selected
credential's positions and original octets, in presentation order. -/
def SelectedDisclosureRows (o : BbsEphOutput r) (fixed : DisclosureScalarMap L) : Prop :=
  (r.scope.disclosureIndexes.zip o.retained.credential.disclosed).mapM
    (fun (index,word) => (fun scalar => (index,scalar)) <$> fixed index word) =
      some o.retained.credentialMatch.disclosures

/-- Recheck precisely the physical selected disclosure reads. All original
wire data, BBS statement/proof and EPH operands are preserved by construction. -/
def recheckDisclosures (o : BbsEphOutput r) (fixed : DisclosureScalarMap L) (rows : SelectedDisclosureRows o fixed) :
    BbsEphOutput {r with disclosures := fixed} :=
  let matched : PresentationCredentialMatch r.layout r.scope fixed o.retained.credential o.retained.selected :=
    {o.retained.credentialMatch with disclosureMapRead := rows}
  let retained : RetainedPresentationEPH r.transfer r.layout r.nonce r.scope fixed o.envelope o.presentation :=
    {o.retained with credentialMatch := matched}
  ⟨o.envelope,o.presentation,retained,o.bbs,retained.read,o.bbsRead,o.issuer⟩

theorem rechecked_registered {base : BbsEphRequest limbs N L} {request : AnnexPresentationRequest}
    (reg : AnnexRequestRegistration base request) (mapped : DisclosureScalarMap L)
    (o : BbsEphOutput {reg.native with disclosures := mapped})
    (rows : SelectedDisclosureRows o base.disclosures) :
    readRegisteredBbsEphOutput base request o.envelope o.presentation =
      some ⟨reg,recheckDisclosures o base.disclosures rows⟩ := by
  let out : BbsEphOutput reg.native := recheckDisclosures o base.disclosures rows
  unfold readRegisteredBbsEphOutput
  rw [reg.read]
  change (readBbsEphOutput reg.native out.envelope out.presentation).bind _ = _
  rw [out.read]
  rfl

end DeviceBinding.AnonymousEnrollment.Search.Runtime

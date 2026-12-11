-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchDisclosureRows

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

/-- A successful fixed callback on the same envelope and presentation
already certifies every selected disclosure value. This follows from
the canonical credential field: the two successful readers both decode it. -/
theorem selectedRows_of_same_wire (mapped : DisclosureScalarMap L)
    (fromSource : BbsEphOutput {base with disclosures := mapped}) (physical : BbsEphOutput base)
    (env : fromSource.envelope = physical.envelope) (wire : fromSource.presentation = physical.presentation) :
    SelectedDisclosureRows fromSource base.disclosures := by
  have parsed := congrArg (readAnnexPresentation base.scope.disclosureCounts base.scope.pluginIds) wire
  have pres := Option.some.inj (fromSource.retained.presentationRead.symm.trans (parsed.trans physical.retained.presentationRead))
  have pos := congrArg (fun q : PresentationReadback => q.credentials[base.layout.credentialIndex]?) pres
  have cred := Option.some.inj (fromSource.retained.credentialAt.symm.trans (pos.trans physical.retained.credentialAt))
  have atRow := congrArg (readSelectedCredential base.layout.credentialIndex) env
  have row := Option.some.inj (fromSource.retained.selectionRead.symm.trans (atRow.trans physical.retained.selectionRead))
  have scalars := congrArg (fun c : SelectedCredential => readDisclosures L c.credential.disclosed) row
  have same := Option.some.inj (fromSource.retained.credentialMatch.disclosed.symm.trans (scalars.trans physical.retained.credentialMatch.disclosed))
  unfold SelectedDisclosureRows
  have moved := congrArg (fun q : PresentationCredential => (base.scope.disclosureIndexes.zip q.disclosed).mapM
    (fun (index,word) => (fun scalar => (index,scalar)) <$> base.disclosures index word)) cred
  exact moved.trans (physical.retained.credentialMatch.disclosureMapRead.trans (congrArg some same.symm))

private theorem readBbsEphOutput_bytes {r : BbsEphRequest limbs N L}
    {envelope : Octets} {presentation : ByteArray} {out : BbsEphOutput r}
    (read : readBbsEphOutput r envelope presentation = some out) :
    out.envelope = envelope ∧ out.presentation = presentation := by
  unfold readBbsEphOutput at read
  split at read
  · contradiction
  · split at read
    · contradiction
    · split at read
      · cases read
        exact ⟨rfl, rfl⟩
      · contradiction

/-- All data selected by an actual registered dispatch belong to the
envelope and original presentation on which the port was run. -/
theorem dispatchBytes {request : AnnexPresentationRequest} {env : Octets} {wire : ByteArray}
    {reg : AnnexRequestRegistration base request} {out : BbsEphOutput reg.native}
    (h : readRegisteredBbsEphOutput base request env wire = some ⟨reg,out⟩) :
    out.envelope = env ∧ out.presentation = wire := by
  unfold readRegisteredBbsEphOutput at h
  rw [reg.read] at h
  change (readBbsEphOutput reg.native env wire).bind _ = _ at h
  cases returned : readBbsEphOutput reg.native env wire with
  | none => rw [returned] at h; cases h
  | some output =>
    rw [returned] at h
    have eq : output = out := eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
    simpa [eq] using readBbsEphOutput_bytes returned

end DeviceBinding.AnonymousEnrollment.Search.Runtime

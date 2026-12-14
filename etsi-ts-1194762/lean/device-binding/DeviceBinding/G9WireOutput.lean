-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9DeviceRequest
import DeviceBinding.RegisteredSchemaDigest
import DeviceBinding.OriginalScalarPluginReadback

namespace DeviceBinding.AcceptedTranscript.G9

variable {limbs coreCount L k : Nat}
variable (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pseudonym : PolynomialPseudonymPortConfig coreCount k)
variable (digest : ByteArray → BindingDigest)

deriving instance DecidableEq for AnnexPluginEntry

/-- A.7.1.6 names the enrolled schema by its A.7.1.4 digest. The credential
    header and BBS domain still contain the entire canonical schema. -/
abbrev NamesSchema (request : AnnexPresentationRequest) (encoded : Octets)
    (hash : ByteArray → BindingDigest) : Prop :=
  (request.credentials.head?).map (·.schemaDigest) = some (SharedShaReplay.schemaReplyBytes hash encoded)

/-- The nonce-indexed BBS/EPH read and both scalar plugin reads on one checked
    request. The envelope is the canonical one-row frame of the request and
    the credential matched by the original presentation parser. -/
structure RegisteredWireOutput where
  request : AnnexPresentationRequest
  oneCredential : request.credentials.length = 1
  threePlugins : request.plugins.length = 3
  schema : NamesSchema request base.scope.issuerSchema digest
  registration : AnnexRequestRegistration base request
  pluginBinding : ScalarPluginRequestBinding base request date pseudonym
  output : BbsEphOutput (atNonce base request.nonce)
  canonicalEnvelope : output.envelope = frameEnvelope ⟨request.context, [frameCredential output.retained.selected.credential]⟩
  scalarResult : OriginalScalarPlugins k
  scalarRead : readOriginalScalarPlugins date pseudonym digest output = some scalarResult

namespace RegisteredWireOutput

variable {base date pseudonym digest} (o : RegisteredWireOutput base date pseudonym digest)

/-- All four slots share the registered verifier nonce and original BBS/EPH output. -/
def original : Σ n : ByteArray, BbsEphOutput (atNonce base n) := ⟨o.request.nonce, o.output⟩

theorem nonceWidth : 16 ≤ o.original.1.size ∧ o.original.1.size ≤ 64 :=
  let ⟨hMin, hMax, _⟩ := o.request.checkWidths_bounds o.registration.widths
  ⟨hMin, hMax⟩

theorem width : o.original.1.size ≤ 64 := o.nonceWidth.2

theorem context : o.request.context = base.scope.context := o.registration.context

include o in
/-- The selected row is the only credential allowed by the request. -/
theorem credentialIndex_zero : base.layout.credentialIndex = 0 := by
  by_contra different
  have outOfRange : o.request.credentials.length ≤ base.layout.credentialIndex := by
    rw [o.oneCredential]
    omega
  have linked := o.registration.issuer
  rw [o.registration.credential, List.getElem?_eq_none outOfRange] at linked
  cases linked

/-- The original public-wire reader reproduces the certified output. -/
theorem originalRead :
    readRegisteredBbsEphOutput base o.request o.output.envelope o.output.presentation =
      some ⟨o.registration, o.output⟩ := by
  unfold readRegisteredBbsEphOutput
  have h := o.output.read
  change readBbsEphOutput o.registration.native o.output.envelope o.output.presentation = some o.output at h
  simp [o.registration.read, h]
  rfl

end RegisteredWireOutput

private def dateEntry (base : BbsEphRequest limbs coreCount L) (date : DateRangePortConfig coreCount) :
    AnnexPluginEntry :=
  ⟨octets "date-range/1".toUTF8, base.layout.credentialIndex, date.context.attributeName.val, date.context.params.val⟩

private def pseudonymEntry (base : BbsEphRequest limbs coreCount L)
    (pseudonym : PolynomialPseudonymPortConfig coreCount k) : AnnexPluginEntry :=
  ⟨octets "pseudonym/1".toUTF8, base.layout.credentialIndex, pseudonym.context.attributeName.val,
    pseudonym.context.params.val⟩

/-- Read the mixed presentation from the original octets. Schema attribute
    lookup and issuer/handler setup are registered independently. -/
def readRegisteredWireOutput (request : AnnexPresentationRequest) (envelope : Octets) (presentation : ByteArray) :
    Option (RegisteredWireOutput base date pseudonym digest) :=
  if hShape : request.credentials.length = 1 ∧ request.plugins.length = 3 ∧
      NamesSchema request base.scope.issuerSchema digest then
    if hEntries : request.plugins[date.context.index.val]? = some (dateEntry base date) ∧
        request.plugins[pseudonym.context.index.val]? = some (pseudonymEntry base pseudonym) then
      match readRegisteredBbsEphOutput base request envelope presentation with
      | none => none
      | some ⟨reg, o⟩ =>
        if hEnv : o.envelope = frameEnvelope ⟨request.context, [frameCredential o.retained.selected.credential]⟩ then
          match hScalar : readOriginalScalarPlugins date pseudonym digest o with
          | none => none
          | some p => some ⟨request, hShape.1, hShape.2.1, hShape.2.2, reg, ⟨hEntries.1, hEntries.2⟩, o, hEnv, p, hScalar⟩
        else none
    else none
  else none

variable {base date pseudonym digest} in
/-- The reader reproduces a registered output at the retained input octets. -/
theorem RegisteredWireOutput.read (o : RegisteredWireOutput base date pseudonym digest) :
    readRegisteredWireOutput base date pseudonym digest o.request o.output.envelope o.output.presentation = some o := by
  have hShape : o.request.credentials.length = 1 ∧ o.request.plugins.length = 3 ∧
      NamesSchema o.request base.scope.issuerSchema digest :=
    ⟨o.oneCredential, o.threePlugins, o.schema⟩
  have hEntries : o.request.plugins[date.context.index.val]? = some (dateEntry base date) ∧
      o.request.plugins[pseudonym.context.index.val]? = some (pseudonymEntry base pseudonym) :=
    ⟨o.pluginBinding.dateEntry, o.pluginBinding.pseudonymEntry⟩
  simp only [readRegisteredWireOutput, dite_eq_left hShape, dite_eq_left hEntries, o.originalRead,
    dite_eq_left o.canonicalEnvelope]
  split
  next hNone => cases hNone.symm.trans o.scalarRead
  next p hp =>
    have same := Option.some.inj (hp.symm.trans o.scalarRead)
    subst p
    cases o
    rfl

private theorem bbsReadInputs {r : BbsEphRequest limbs coreCount L} {envelope : Octets}
    {presentation : ByteArray} {o : BbsEphOutput r}
    (h : readBbsEphOutput r envelope presentation = some o) :
    o.envelope = envelope ∧ o.presentation = presentation := by
  unfold readBbsEphOutput at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases Option.some.inj h
        exact ⟨rfl, rfl⟩
      · cases h

/-- A successful read retains the same request and unmodified octets it received. -/
theorem readRegisteredWireOutput_inputs {request : AnnexPresentationRequest} {envelope : Octets}
    {presentation : ByteArray} {o : RegisteredWireOutput base date pseudonym digest}
    (read : readRegisteredWireOutput base date pseudonym digest request envelope presentation = some o) :
    o.request = request ∧ o.output.envelope = envelope ∧ o.output.presentation = presentation := by
  unfold readRegisteredWireOutput at read
  split at read
  · split at read
    · split at read
      · cases read
      next hB =>
        split at read
        · split at read
          · cases read
          · cases Option.some.inj read
            unfold readRegisteredBbsEphOutput at hB
            obtain ⟨_, _, hOut⟩ := Option.bind_eq_some_iff.mp hB
            obtain ⟨output, hOutput, same⟩ := Option.bind_eq_some_iff.mp hOut
            cases Option.some.inj same
            exact ⟨rfl, bbsReadInputs hOutput⟩
        · cases read
    · cases read
  · cases read

end DeviceBinding.AcceptedTranscript.G9

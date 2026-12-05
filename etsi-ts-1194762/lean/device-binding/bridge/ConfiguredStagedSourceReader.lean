-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalAcl2Target
import RegisteredSchemaRouter
import ProvisionedRetainedSourceRead
import DeviceBinding.BbsWireOperands
import DeviceBinding.DisclosureOctets
import DeviceBinding.FullEnvelopeFraming

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd AcceptedTranscript Socket CanonicalFourSlot

variable {limbs coreCount L : Nat}

private def cacheSha (cache : VerifierReadAlists) (key : ByteArray) : Option Nat := do
  let word ← cache.sha.lookup (octets key)
  if word.length = 32 then some (unsigned word) else none

/-- The three original cells in their dependency order, interpreted using
    the finite first-match table acquired by the read-only program. -/
def sourceXmdWordAt (cache : VerifierReadAlists) (message dst : ByteArray) : Option Nat := do
  if dst.size > 255 then none else
    let b0 ← cacheSha cache (b0Key message dst)
    let b1 ← cacheSha cache (blockKey b0 1 dst)
    let b2 ← cacheSha cache (blockKey (b0 ^^^ b1) 2 dst)
    pure (b1 * 2^128 + b2 / 2^128)

private theorem cacheSha_at_word (cache : VerifierReadAlists) (key : ByteArray)
    (word : BindingDigest) (retained : cache.sha.lookup (octets key) = some (frameUint 32 word.val)) :
    cacheSha cache key = some word.val := by
  have bound : word.val < 256 ^ 32 := by
    simpa only [show (256 : Nat)^32 = 2^256 by decide] using word.isLt
  simp [cacheSha, retained, frameUint_length, unsigned_frameUint _ _ bound]

/-- Partial-table expansion returns the original numerical XMD word as
    soon as its three actual cells are retained. The next address depends
    on the exact byte replies at the previous addresses. -/
theorem sourceXmdWordAt_eq_fixedExpand (cache : VerifierReadAlists) (table : ByteArray → BindingDigest)
    (message dst : ByteArray) (dstWidth : dst.size ≤ 255)
    (first : cache.sha.lookup (octets (b0Key message dst)) =
      some (frameUint 32 (table (b0Key message dst)).val))
    (second : let b0 := table (b0Key message dst)
      cache.sha.lookup (octets (blockKey b0.val 1 dst)) =
        some (frameUint 32 (table (blockKey b0.val 1 dst)).val))
    (third : let b0 := table (b0Key message dst)
      let b1 := table (blockKey b0.val 1 dst)
      cache.sha.lookup (octets (blockKey (b0.val ^^^ b1.val) 2 dst)) =
        some (frameUint 32 (table (blockKey (b0.val ^^^ b1.val) 2 dst)).val)) :
    sourceXmdWordAt cache message dst = some (toFieldWord (fixedExpand table message dst)).val := by
  dsimp only at second third
  have h0 := cacheSha_at_word cache _ _ first
  have h1 := cacheSha_at_word cache _ _ second
  have h2 := cacheSha_at_word cache _ _ third
  simp only [sourceXmdWordAt, ite_eq_right (Nat.not_lt.mpr dstWidth),
    h0, h1, h2, Option.bind_eq_bind, Option.bind_some, fixedExpand, toFieldWord_output_val]
  rfl

private def disclosedAt (cache : VerifierReadAlists) (credential : PresentationCredential) :
    Option (List Nat) :=
  credential.disclosed.mapM (fun word => (· % blsOrder) <$> sourceXmdWordAt cache (bytes word) disclosureOctetsTag)

/-- Prepare the one registered issuer's CD7 job from its original BBS
    proof, the canonical request positions, and the actual setup cells. -/
noncomputable def registeredCd7Job (r : BbsEphRequest limbs coreCount L)
    (credential : PresentationCredential) (cache : VerifierReadAlists) : Option SourceXmdJob := do
  if credential.disclosed.length ≠ r.scope.disclosureIndexes.length then none else
    let words ← readBbsProofWords L credential.disclosed.length coreCount credential.bbsProof
    let disclosed ← disclosedAt cache credential
    let domain ← sourceXmdWordAt cache (bytes (configuredDomainPayload r)) (bytes bbsDomainDst)
    let publicRows := r.scope.disclosureIndexes.zip (disclosed.map (Nat.cast : Nat → BLSScalar))
    let source := wireCD7Inputs r.generators r.pedersen (domain : BLSScalar) publicRows r.layout.layout.indexes
      words (framePresentationHeader (octets r.nonce) r.scope.context)
    pure (bytes (canonicalCD7.challengePreimage serializeG1 source), bytes bbsChallengeDst)

/-- Single-credential deployment. The schema query is keyed on the
    registered original schema and the BBS setup and envelope map jobs use
    the original disclosed OCTETS values. -/
noncomputable def registeredSourceCredentialPlan (r : BbsEphRequest limbs coreCount L)
    (parsed : Option PresentationReadback) : SourceCredentialReadPlan :=
  let credential := parsed.bind fun p => p.credentials[r.layout.credentialIndex]?
  let maps := (credential.map (·.disclosed)).getD [] |>.map (fun word => (bytes word, disclosureOctetsTag))
  ⟨[octets (registeredSchemaAddress r.scope.issuerSchema)],
    maps ++ [(bytes (configuredDomainPayload r), bytes bbsDomainDst)] ++ maps,
    fun cache => (credential.bind fun row => registeredCd7Job r row cache).toList⟩

/-- Registration data for a device attribute in the one issuer's schema.
    Lookup is fixed before the public schema and proof reads. -/
structure RegisteredSourceDeviceAttribute where
  name : Octets
  bits : Nat
  allowed : bits = 64 ∨ bits = 96 ∨ bits = 128

private def decodedDeviceParams (bits : Nat) (params : Octets) : Option (Profile × TransferConfig) := do
  let mode :: len :: rest := params | none
  if mode ≠ 1 then none else
    let label := rest.take len.toNat
    let [reps, bcHi, bcLo, bfHi, bfLo] := rest.drop len.toNat | none
    let profile ←
      if label = octets (deviceProfileBytes .sharedBit) then some .sharedBit
      else if label = octets (deviceProfileBytes .separatePA) then some .separatePA else none
    let cfg : TransferConfig :=
      ⟨bits, reps.toNat, 256 * bcHi.toNat + bcLo.toNat, 256 * bfHi.toNat + bfLo.toNat⟩
    if 1 ≤ cfg.reps ∧ cfg.reps ≤ 4 ∧ cfg.bc % 8 = 0 ∧ 64 ≤ cfg.bc ∧ cfg.bc ≤ 128 ∧
        8 ≤ cfg.bf ∧ cfg.bf ≤ 32 ∧ cfg.bx + cfg.bc + cfg.bf ≤ 254 ∧ 128 ≤ cfg.reps * cfg.bc then
      some (profile, cfg)
    else none

/-- Prepare one original mode-1 proof slot from its own attribute width,
    parameters, proof and the whole reconstructed envelope. -/
def registeredSourceDevicePlan (request : AnnexPresentationRequest)
    (attrs : List RegisteredSourceDeviceAttribute) (envelope : Octets)
    (parsed : PresentationReadback) (slot : Nat) : Option SourceDeviceReadPlan := do
  let entry ← request.plugins[slot]?
  let plugin ← parsed.plugins[slot]?
  if entry.id ≠ octets "ecdsa-pop/1".toUTF8 ∨ entry.credential ≠ 0 ∨ plugin.id ≠ entry.id then
    none
  else
    let attr ← attrs.find? (fun attr => attr.name == entry.attributeName)
    let (profile, cfg) ← decodedDeviceParams attr.bits entry.params
    let limbs := 2 * ((256 + attr.bits - 1) / attr.bits)
    let proof ← readEPH limbs cfg (bytes plugin.proof)
    let message ← frameDeviceMessage
      ⟨entry.id, slot, entry.attributeName, entry.params, envelope, proof.tomCommitments,
        octets request.nonce, proof.holderNonce⟩
    pure ⟨(message, proof.tail), profile, limbs, cfg.reps⟩

/-- The selected issuer's positions and statement framing are fixed by
    the same registration as the proof parser. -/
def registeredSourceCredentialConfig (r : BbsEphRequest limbs coreCount L) : FullEnvelopeCredentialConfig :=
  ⟨L, r.scope.issuerKey, r.scope.issuerSchema, r.scope.disclosureIndexes.map Fin.val,
    (List.ofFn r.layout.layout.indexes).map Fin.val⟩

/-- The stages use one registered schema and issuer, the exact selected
    positions, the original Annex wire, and the fixed registry of device
    attributes. The pure source exporter retains the full vetoes. -/
noncomputable def registeredStagedAcl2Export
    {r : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    (registration : AnnexRequestRegistration r request)
    (attrs : List RegisteredSourceDeviceAttribute) (input : ByteArray)
    (emitFields : VerifierReadAlists → Acl2ExportValue) : StagedFullSourceProgram DecodedOriginalExport :=
  let config := registeredSourceCredentialConfig r
  let parsed := fullEnvelopePresentation [config] r.scope.pluginIds input
  let deviceInputs := fun cache => do
    let p ← parsed
    let credential ← p.credentials[0]?
    let mapped ← disclosedAt cache credential
    let envelope ← buildFullEnvelope r.scope.context [config] r.scope.pluginIds input [mapped]
    pure (p, envelope)
  let deviceSlots := fun cache =>
    let inputs := deviceInputs cache
    (List.range request.plugins.length).map fun slot =>
      inputs.bind fun (p,envelope) => registeredSourceDevicePlan request attrs envelope p slot
  stagedAcl2Export (request.credentials.length == 1)
    (registeredSourceCredentialPlan registration.native parsed) deviceSlots r.layout.pluginIndex emitFields

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.registeredStagedAcl2Export

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.sourceXmdWordAt_eq_fixedExpand

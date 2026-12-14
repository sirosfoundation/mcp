-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletSchema
import DeviceBinding.FourWalletIssuer
import DeviceBinding.FourWalletRegistration

/-! Construct the original A.7.1 request, registration, slot positions and
wallet public parameters once. The request names the full issuer schema
by its digest. No commitment, blinding or verifier outcome is an input. -/

namespace DeviceBinding.AcceptedTranscript.FourWallet
open G9 G2 G1 Socket

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Inputs of the primitive interpretations and the sampled issuer.
The three hash reads are for the fixed scope and the full BBS domain. -/
structure Parameters where
  x : BLSScalar
  bp₂ : BlsG2
  x_ne : x ≠ 0
  bp_ne : bp₂ ≠ 0
  gen : SigGens BlsG1 6
  ped : PedGens BlsG1
  cyclic : Function.Bijective (fun u : BLSScalar => u • ped.Y1)
  distinct : ((gen.Q1 :: List.ofFn gen.H).all (fun point => point != 0 && point != gen.P1)) = true ∧
    (gen.Q1 :: List.ofFn gen.H).Nodup
  digest : ByteArray → BindingDigest
  h2s : BbsHashToScalar
  h2c : Octets → Octets → Option BlsG1
  op : BlsG1
  z : BLSScalar
  bp₁ : BlsG1
  domain : BLSScalar
  scopeRead : h2c pseudonymScopeDST nymParams = some op
  zRead : h2s pseudonymScalarDST nymParams = some z
  bpRead : readBlsG1 false (bytes pseudonymBasePointOctets) = some bp₁
  op_ne : op ≠ 0
  op_diff : op ≠ bp₁
  domainRead : h2s bbsDomainDst
    (bbsDomainPayload (issuerKey (x • bp₂)) (frameCredentialHeader 6 encodedSchema) gen) = some domain

/-- 32-byte nonces are allowed in A.7.1.6. -/
abbrev Nonce := {n : ByteArray // n.size = 32}

namespace Parameters

variable (p : Parameters) (read : DisclosureScalarMap 6) (n : Nonce)

noncomputable def pk : BlsG2 := p.x • p.bp₂

noncomputable def original : AnnexPresentationRequest :=
  request (issuerKey p.pk) n.val p.digest

def pm : PolynomialPseudonymPortConfig 6 1 where
  context := seedContext
  positions := fun _ => 1
  countBound := by decide
  hashToCurve := p.h2c
  hashToScalar := p.h2s
  scopePoint := p.op
  scopeScalar := p.z
  basePoint := p.bp₁
  scopePointRead := p.scopeRead
  scopeScalarRead := p.zRead
  basePointRead := p.bpRead

noncomputable def base : BbsEphRequest 4 6 6 where
  transfer := cfg
  layout := layout
  nonce := n.val
  scope := ⟨[0], entries.map (·.id), (p.original n).context, issuerKey p.pk, encodedSchema, []⟩
  disclosures := read
  generators := p.gen
  pedersen := p.ped
  hashToScalar := p.h2s
  issuer := p.pk
  width := by decide

noncomputable def registration : AnnexRequestRegistration (p.base read n) (p.original n) where
  entry := ⟨octets "ecdsa-pop/1".toUTF8, 0, octets "device_key".toUTF8, deviceParams⟩
  widths := widthChecks _ _ _ (issuerKey_length _) n.property
  entryAt := rfl
  deviceId := rfl
  credential := rfl
  attributeMatches := rfl
  params := by change deviceParams = octets (bytes deviceParams); simp [octets, bytes]
  context := rfl
  pluginIds := rfl
  disclosureCounts := rfl
  issuer := rfl

noncomputable def context : RegisteredFrameContext (p.base read n) date p.pm where
  request := p.original n
  oneCredential := rfl
  threePlugins := rfl
  schemaSize := show encodedSchema.length < 9000 by rw [schema_width.1]; decide
  registration := p.registration read n
  pluginBinding := ⟨rfl, rfl⟩
  disclosedBytes := []
  count := rfl
  indexCount := rfl
  disclosed := []
  disclosureRead := rfl
  disclosureOrder := List.Pairwise.nil
  issuerFrame := rfl
  issuerNonidentity := issuer_nonzero _ _ p.x_ne p.bp_ne

noncomputable def plan :
    IndexPlan (atNonce (p.base read n) (p.original n).nonce).bbsPortRequest (fun _ => false) 6 where
  hidden := id
  enumeration := by decide
  committedPos := id
  committed _ := rfl
  ordered := by
    change (List.ofFn fun b : Fin 6 => b.val).Pairwise (· < ·)
    decide
  bound := by decide
  count := by decide

noncomputable def publicData : PublicParameters (p.context read n) 6 where
  shown := fun _ => false
  plan := p.plan read n
  domain := p.domain
  bp₂ := p.bp₂
  cyclic := p.cyclic
  digest := p.digest
  schema := request_names _ _ _
  deviceCap := 128
  transferSets := 32
  bbsRetries := 1
  nym := p.op

/-- The modeled request reader accepts our construction and keeps exactly
the given enrollment index and verifier nonce. -/
theorem registered_request :
    registerAnnexRequest (p.base read n) (p.original n) = some (p.registration read n) ∧
    (p.original n).nonce = n.val ∧
    NamesSchema (p.original n) encodedSchema p.digest ∧
    readBlsIssuerKey (bytes (issuerKey p.pk)) = some p.pk := by
  refine ⟨(p.registration read n).read, rfl, request_names _ _ _, ?_⟩
  have eq : bytes (issuerKey p.pk) = encodeBlsG2Point p.pk.val := by simp [issuerKey, bytes, octets]
  rw [eq]
  exact readBlsIssuerKey_encode _ (issuer_nonzero _ _ p.x_ne p.bp_ne)

/-- The nonce is a verifier input. The issuer domain uses the public key
and the entire canonical schema, with the same hash-to-scalar interpretation. -/
theorem domain_registered :
    ((p.base read n).issuerSetup p.bp₂).domainAt p.pk = some p.domain := p.domainRead

theorem orderedPositions :
    let b := p.base read n
    List.ofFn b.bbsPortRequest.indexes = List.finRange 6 ∧
    b.bbsPortRequest.indexes date.position = 0 ∧
    b.bbsPortRequest.indexes (p.pm.positions 0) = 1 ∧
    List.ofFn (fun j => (b.bbsPortRequest.indexes (b.layout.layout.position j)).val) = [2,3,4,5] ∧
    List.ofFn (fun j => (b.layout.layout.limbsSignedIndex j).val) = [2,3,4,5] := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · change List.ofFn (id : Fin 6 → Fin 6) = List.finRange 6
    decide
  · change List.ofFn (fun j : Fin 4 => j.succ.succ.val) = [2,3,4,5]
    decide
  · change List.ofFn (fun j : Fin 4 => j.succ.succ.val) = [2,3,4,5]
    decide

theorem sameCommitments (D : Fin 6 → BlsG1) :
    let pub := p.publicData read n
    (pub.datePublic D).commitment = D 0 ∧
    (pub.pseudonymPublic D).commitments 0 = D 1 ∧
    (pub.pointContext D).stmt.commitments = List.ofFn (fun j : Fin 4 => D j.succ.succ) := by
  exact ⟨rfl, rfl, rfl⟩

end Parameters
end DeviceBinding.AcceptedTranscript.FourWallet

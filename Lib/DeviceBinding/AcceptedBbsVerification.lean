-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedPresentation
import Agm.Bbs.Model

namespace DeviceBinding.AcceptedTranscript

open Socket

set_option exponentiation.threshold 1024

/-- The BBS hash-to-scalar primitive receives its domain tag and exact payload. -/
abbrev BbsHashToScalar := Octets → Octets → Option BLSScalar

def bbsDomainDst : Octets := bbsApiId ++ octets "H2S_".toUTF8

def bbsChallengeDst : Octets := bbsApiId ++ octets "COM_DIS_ETSI_PROOF_V1_H2S_".toUTF8

/-- The A.6.2.3 hash payload, from the independently configured generators,
    exact compressed issuer key and canonical credential header. -/
def bbsDomainPayload {schemaWidth : Nat} (issuer header : Octets)
    (generators : SigGens BlsG1 schemaWidth) : Octets :=
  issuer ++ frameUint 8 schemaWidth ++ serializeG1 generators.Q1 ++
    (List.ofFn generators.H).flatMap serializeG1 ++ bbsApiId ++ frameUint 8 header.length ++ header

/-- The same proof values consumed by the existing typed `Agm.Bbs` equations. -/
def BbsProofWords.nativeProof {undisclosed committed : Nat}
    (words : BbsProofWords undisclosed committed) : Agm.Bbs.Proof BLSScalar where
  ehat := words.responses ⟨0, by omega⟩
  r1hat := words.responses ⟨1, by omega⟩
  r3hat := words.responses ⟨2, by omega⟩
  mhat := List.ofFn fun i : Fin undisclosed => words.responses ⟨3 + i.val, by omega⟩
  shat := List.ofFn fun i : Fin committed => words.openingsAndChallenge i.castSucc
  c := words.openingsAndChallenge (Fin.last committed)

structure BbsVerifierInput where
  statement : Agm.Bbs.Stmt BLSScalar BlsG1 Octets
  proof : Agm.Bbs.Proof BLSScalar
  issuer : BlsG2

/-- Prepare the typed core verifier from the same raw BCDP credential used by
    the device port. Pairing bases and hash-to-curve generator derivations
    are provided by the configured ciphersuite. -/
def readBbsVerifierInput {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    (r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input)
    (generators : SigGens BlsG1 L) (pedersen : PedGens BlsG1) (hashToScalar : BbsHashToScalar) :
    Option BbsVerifierInput := do
  let generatorList := generators.Q1 :: List.ofFn generators.H
  if !(generatorList.all (fun pt => pt != 0 && pt != generators.P1)) ∨ ¬generatorList.Nodup then none else
  let proof ← readBbsProofWords L r.credential.disclosed.length coreCount r.credential.bbsProof
  let domain ← hashToScalar bbsDomainDst
    (bbsDomainPayload r.selected.credential.issuerPk r.selected.credential.header generators)
  let indexed := r.credentialMatch.disclosures
  let disclosed := List.ofFn fun i : Fin L => ((indexed.find? (fun entry => entry.1 == i)).map Prod.snd)
  let statement : Agm.Bbs.Stmt BLSScalar BlsG1 Octets :=
    ⟨generators.P1, generators.Q1, List.ofFn generators.H, pedersen.Y0, pedersen.Y1, domain,
      disclosed, (List.ofFn request.layout.indexes).map Fin.val,
      proof.firstPoints 0, proof.firstPoints 1, proof.firstPoints 2, List.ofFn proof.commitments,
      framePresentationHeader (octets nonce) scope.context⟩
  pure ⟨statement, proof.nativeProof, r.retained.2.issuer⟩

/-- A successful preparation uses the exact raw BBS responses and first
    points, and the same configured issuer point retained by the device. -/
theorem readBbsVerifierInput_original {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input}
    {generators : SigGens BlsG1 L} {pedersen : PedGens BlsG1} {hashToScalar : BbsHashToScalar}
    {prepared : BbsVerifierInput} (h : readBbsVerifierInput r generators pedersen hashToScalar = some prepared) :
    ∃ proof, readBbsProofWords L r.credential.disclosed.length coreCount r.credential.bbsProof = some proof ∧
      prepared.issuer = r.retained.2.issuer ∧ prepared.proof = proof.nativeProof ∧
      prepared.statement.Abar = proof.firstPoints 0 ∧ prepared.statement.Bbar = proof.firstPoints 1 ∧
      prepared.statement.D = proof.firstPoints 2 ∧ prepared.statement.C = List.ofFn proof.commitments ∧
      prepared.statement.cidx = (List.ofFn request.layout.indexes).map Fin.val ∧
      prepared.statement.disclosed = (List.ofFn fun i : Fin L =>
        ((r.credentialMatch.disclosures.find? (fun entry => entry.1 == i)).map Prod.snd)) ∧
      prepared.statement.ctx = framePresentationHeader (octets nonce) scope.context ∧
      hashToScalar bbsDomainDst (bbsDomainPayload r.selected.credential.issuerPk r.selected.credential.header
        generators) = some prepared.statement.domain := by
  unfold readBbsVerifierInput at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨proof, hProof, hNext⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hDomain, hResult⟩ := Option.bind_eq_some_iff.mp hNext
    cases Option.some.inj hResult
    exact ⟨proof, hProof, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hDomain⟩

/-- The selected native BBS preparation succeeds on a canonically framed
    proof once the independently configured generators and actual domain
    answer are supplied. It keeps the original typed proof words. -/
theorem readBbsVerifierInput_frame {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    (r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input)
    (generators : SigGens BlsG1 L) (pedersen : PedGens BlsG1)
    (hashToScalar : BbsHashToScalar) (domain : BLSScalar)
    (words : BbsProofWords (L - r.credential.disclosed.length) coreCount)
    (hFrame : r.credential.bbsProof = words.frame)
    (hCanonical : words.Canonical)
    (hDisclosed : r.credential.disclosed.length ≤ L)
    (hCommitted : coreCount ≤ L - r.credential.disclosed.length)
    (hWidth : L ≤ 128)
    (hGenerators : ((generators.Q1 :: List.ofFn generators.H).all (fun pt => pt != 0 && pt != generators.P1)) = true ∧
      (generators.Q1 :: List.ofFn generators.H).Nodup)
    (hDomain : hashToScalar bbsDomainDst
      (bbsDomainPayload r.selected.credential.issuerPk r.selected.credential.header generators) = some domain) :
    ∃ prepared, readBbsVerifierInput r generators pedersen hashToScalar = some prepared ∧
      prepared.issuer = r.retained.2.issuer ∧ prepared.proof = words.nativeProof ∧
      prepared.statement.Abar = words.firstPoints 0 ∧ prepared.statement.Bbar = words.firstPoints 1 ∧
      prepared.statement.D = words.firstPoints 2 ∧ prepared.statement.C = List.ofFn words.commitments ∧
      prepared.statement.cidx = (List.ofFn request.layout.indexes).map Fin.val ∧
      prepared.statement.ctx = framePresentationHeader (octets nonce) scope.context := by
  have hProof : readBbsProofWords L r.credential.disclosed.length coreCount r.credential.bbsProof = some words := by
    rw [hFrame]
    exact readBbsProofWords_frame words hDisclosed hCommitted hWidth hCanonical
  have hRead : ∃ prepared, readBbsVerifierInput r generators pedersen hashToScalar = some prepared := by
    simp [readBbsVerifierInput, hGenerators.1, hGenerators.2, hProof, hDomain]
  obtain ⟨prepared, hRead⟩ := hRead
  obtain ⟨wordRead, hWordRead, hIssuer, hNative, hA, hB, hD, hC, hIndexes, _, hContext, _⟩ :=
    readBbsVerifierInput_original hRead
  have hSame : wordRead = words := Option.some.inj (hWordRead.symm.trans hProof)
  subst wordRead
  exact ⟨prepared, hRead, hIssuer, hNative, hA, hB, hD, hC, hIndexes, hContext⟩

/-- The sparse signed-index sequence serialized in the BBS challenge. -/
def bbsDisclosedRecords (table : List (Option BLSScalar)) : List (Nat × BLSScalar) :=
  table.zipIdx.filterMap (fun (value, index) => value.map (fun scalar => (index, scalar)))

def frameBbsDisclosure (entry : Nat × BLSScalar) : Octets :=
  frameUint 8 entry.1 ++ frameUint 32 entry.2.val

def frameBbsCommitment (entry : Nat × BlsG1 × BlsG1) : Octets :=
  frameUint 8 entry.1 ++ serializeG1 entry.2.1 ++ serializeG1 entry.2.2

/-- A.5.7.5 proof challenge payload for the actual recomputed first message. -/
def bbsChallengePayload (s : Agm.Bbs.Stmt BLSScalar BlsG1 Octets) (first : Agm.Bbs.Commit BlsG1) : Octets :=
  let disclosures := bbsDisclosedRecords s.disclosed
  let commitments := s.cidx.zip (s.C.zip first.Ct)
  frameUint 8 disclosures.length ++ disclosures.flatMap frameBbsDisclosure ++
  [s.Abar, s.Bbar, s.D, first.T1, first.T2].flatMap serializeG1 ++ frameUint 32 s.domain.val ++
  frameUint 8 commitments.length ++ commitments.flatMap frameBbsCommitment ++
  frameUint 8 s.ctx.length ++ s.ctx ++ frameUint 8 s.C.length ++ s.C.flatMap serializeG1

/-- The challenge hashes the original statement and the first message
    recomputed by the existing typed BBS verifier. -/
def BbsVerifierInput.challengePayload (input : BbsVerifierInput) : Octets :=
  bbsChallengePayload input.statement (Agm.Bbs.firstMsg input.statement input.proof)

/-- The four operands of the native BBS pairing check, in comparison order. -/
def BbsVerifierInput.pairingOperands (input : BbsVerifierInput) (bp2 : BlsG2) : Octets :=
  serializeG1 input.statement.Abar ++ octets (encodeBlsG2Point input.issuer.val) ++
    serializeG1 input.statement.Bbar ++ octets (encodeBlsG2Point bp2.val)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

/-- Check the typed BBS equations and the challenge associated with that
    exact payload. Pairing and hash-to-scalar are the two primitive inputs. -/
def checkBbsVerifierInput (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (hashToScalar : BbsHashToScalar) (input : BbsVerifierInput) : Bool :=
  let pairing : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT := ⟨pair, bp2, input.issuer⟩
  (Agm.Bbs.fs pairing).checks input.statement input.proof &&
    hashToScalar bbsChallengeDst input.challengePayload == some input.proof.c

/-- The explicit primitive contract at the acceptance boundary. The first
    conjunct is the native verifier's typed check, including the pairing
    equation at the retained issuer point. -/
theorem checkBbsVerifierInput_iff (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (hashToScalar : BbsHashToScalar) (input : BbsVerifierInput) :
    checkBbsVerifierInput pair bp2 hashToScalar input = true ↔
    (Agm.Bbs.fs ⟨pair, bp2, input.issuer⟩).checks input.statement input.proof = true ∧
      hashToScalar bbsChallengeDst input.challengePayload = some input.proof.c := by
  simp [checkBbsVerifierInput, Bool.and_eq_true]

/-- Check the original selected BBS credential through the native typed
    verifier and the two cryptographic primitive interfaces. -/
def checkRetainedBbs {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    (r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input)
    (generators : SigGens BlsG1 L) (pedersen : PedGens BlsG1)
    (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (hashToScalar : BbsHashToScalar) : Bool :=
  match readBbsVerifierInput r generators pedersen hashToScalar with
  | none => false
  | some prepared => checkBbsVerifierInput pair bp2 hashToScalar prepared

/-- A successful check arises from the original proof and verifies the native
    BBS checks and the exact challenge byte payload at the retained issuer. -/
theorem checkRetainedBbs_iff {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    (r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input)
    (generators : SigGens BlsG1 L) (pedersen : PedGens BlsG1)
    (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (hashToScalar : BbsHashToScalar) : checkRetainedBbs r generators pedersen pair bp2 hashToScalar = true ↔
    ∃ prepared, readBbsVerifierInput r generators pedersen hashToScalar = some prepared ∧
      (Agm.Bbs.fs ⟨pair, bp2, r.retained.2.issuer⟩).checks prepared.statement prepared.proof = true ∧
      hashToScalar bbsChallengeDst prepared.challengePayload = some prepared.proof.c := by
  unfold checkRetainedBbs
  split
  next h => simp [h]
  next prepared h =>
    obtain ⟨_, _, hIssuer, _⟩ := readBbsVerifierInput_original h
    simp only [checkBbsVerifierInput_iff, hIssuer, h, Option.some.injEq, exists_eq_left']

end DeviceBinding.AcceptedTranscript

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AcceptedSourceInput
import DeviceBinding.BbsSourceChecks

namespace DeviceBinding.AcceptedTranscript

open SharedShaReplay SharedShaXmd

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {E1 E2 Target GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
variable {limbs L count : Nat}

/-- The fixed admitted source codec and its interpretation in the
    selected nonidentity CD5 word reader. -/
structure CD5SourceCodecInterpretation (src : CD7RecomputeInterpretation E1) where
  read : ByteArray → Option E1
  native : ∀ bytes point, read bytes = some point → readBlsG1 false bytes = some (src.point point)

/-- The selected BBS operands from one accepted source execution. Its
    pairing and numerical challenge checks refer to the source points
    and original CD-5 word, before the native verifier evaluates them. -/
structure AcceptedBbsSourceProjection (src : CD7RecomputeInterpretation E1) (encode : E1 → Octets)
    (codec : CD5SourceCodecInterpretation src) (pairing : BlsPairingInterpretation E1 E2 Target GT) (issuer : E2)
    (table : ByteArray → BindingDigest) (credential : PresentationCredential) (L count : Nat) where
  rows : CD7SourceRows E1 L (L - credential.disclosed.length) count
  original : rows.words.frame encode = credential.bbsProof
  first : ∀ i, codec.read (bytes (encode (rows.words.firstPoints i))) = some (rows.words.firstPoints i)
  commitments : ∀ i, codec.read (bytes (encode (rows.words.commitments i))) = some (rows.words.commitments i)
  responses : ∀ i, 0 < rows.words.responses i ∧ rows.words.responses i < blsOrder
  openings : ∀ i, 0 < rows.words.openingsAndChallenge i ∧ rows.words.openingsAndChallenge i < blsOrder
  disclosures : ∀ p ∈ rows.disclosed, p.2 < blsOrder
  pairingOk : pairing.sourceCheck (rows.words.firstPoints 0) (rows.words.firstPoints 1) issuer
  challenge : sourceFixedExpand (fun key => table (bytes key))
    (src.challengePreimage encode (rows.inputs src.identity)) bbsChallengeDst % blsOrder =
      rows.words.openingsAndChallenge (Fin.last count)

/-- Apply the accepted source BBS checks to the exact selected native
    read, after matching the source credential and original public rows. -/
theorem AcceptedBbsSourceProjection.atRead {cfg : TransferConfig}
    {request : RegisteredRequest limbs count L} {nonce input : ByteArray} {scope : PresentationScope L}
    {mapper : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope mapper envelope input}
    {src : CD7RecomputeInterpretation E1} {encode : E1 → Octets} {pairing : BlsPairingInterpretation E1 E2 Target GT}
    {codec : CD5SourceCodecInterpretation src} {issuer : E2} {table : ByteArray → BindingDigest}
    {credential : PresentationCredential}
    (source : AcceptedBbsSourceProjection src encode codec pairing issuer table credential L count)
    (same : r.credential = credential)
    (hEncode : ∀ p, encode p = serializeG1 (src.point p))
    (g1 : pairing.g1 = src.point)
    {generators : Socket.SigGens BlsG1 L} {pedersen : Socket.PedGens BlsG1} {hash : BbsHashToScalar}
    {prepared : BbsVerifierInput} (read : readBbsVerifierInput r generators pedersen hash = some prepared)
    (generatorRows : source.rows.nativeGenerators src.point = generators)
    (pedersenRows : source.rows.nativePedersen src.point = pedersen)
    (domain : source.rows.domain = prepared.statement.domain.val)
    (disclosed : source.rows.nativeDisclosed = r.credentialMatch.disclosures)
    (indexes : source.rows.indexes = request.layout.indexes)
    (header : source.rows.header = framePresentationHeader (octets nonce) scope.context)
    (hDisclosed : credential.disclosed.length ≤ L) (hCommitted : count ≤ L - credential.disclosed.length)
    (hWidth : L ≤ 128) (bp2 : BlsG2)
    (issuerPoint : pairing.g2 issuer = r.retained.2.issuer)
    (bp2Point : pairing.g2 pairing.sourceBP2 = bp2) :
    ∃ words : BbsProofWords (L - r.credential.disclosed.length) count,
      readBbsProofWords L r.credential.disclosed.length count r.credential.bbsProof = some words ∧
      pairing.pair (words.firstPoints 0) r.retained.2.issuer = pairing.pair (words.firstPoints 1) bp2 ∧
      bbsChallengeReplyAt table (canonicalCD7.challengePreimage serializeG1
        (wireCD7Inputs generators pedersen prepared.statement.domain r.credentialMatch.disclosures
          request.layout.indexes words (framePresentationHeader (octets nonce) scope.context))) = words.nativeProof.c := by
  subst credential
  have registration : source.rows.Registered r src.point generators pedersen prepared.statement.domain :=
    ⟨generatorRows, pedersenRows, domain, disclosed, indexes, header⟩
  exact ⟨_, source.rows.observedChecks_of_publicTables src encode hEncode read registration source.original
    (fun i => codec.native _ _ (source.first i)) (fun i => codec.native _ _ (source.commitments i))
    source.responses source.openings source.disclosures hDisclosed hCommitted hWidth
    pairing g1 issuer bp2 issuerPoint bp2Point source.pairingOk table source.challenge⟩

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.AcceptedBbsSourceProjection.atRead

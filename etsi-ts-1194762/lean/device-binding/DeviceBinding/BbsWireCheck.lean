-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsWireShape
import DeviceBinding.BbsWireOperands

namespace DeviceBinding.AcceptedTranscript

/-- An accepted source pairing on the original parsed points and the public
XMD reply at the independently reconstructed CD-7 input suffice for the
native BBS verifier. All shape and challenge-agreement fields are derived. -/
theorem checkBbsVerifierInput_of_wireChecks {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq GT] {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {mapper : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope mapper envelope input}
    {generators : Socket.SigGens BlsG1 L} {pedersen : Socket.PedGens BlsG1} {hash : BbsHashToScalar}
    {prepared : BbsVerifierInput}
    (ordered : ((List.ofFn request.layout.indexes).map Fin.val).Pairwise (· < ·))
    (separate : ∀ i, request.layout.indexes i ∉ scope.disclosureIndexes)
    (read : readBbsVerifierInput r generators pedersen hash = some prepared)
    {words : BbsProofWords (L - r.credential.disclosed.length) coreCount}
    (parsed : readBbsProofWords L r.credential.disclosed.length coreCount r.credential.bbsProof = some words)
    {domain : BLSScalar}
    (provisioned : hash bbsDomainDst
      (bbsDomainPayload r.selected.credential.issuerPk r.selected.credential.header generators) = some domain)
    (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (pairing : pair (words.firstPoints 0) r.retained.2.issuer = pair (words.firstPoints 1) bp2)
    (challenge : hash bbsChallengeDst
      (canonicalCD7.challengePreimage serializeG1 (wireCD7Inputs generators pedersen domain
        r.credentialMatch.disclosures request.layout.indexes words (framePresentationHeader (octets nonce) scope.context)))
        = some words.nativeProof.c) :
    checkBbsVerifierInput pair bp2 hash prepared = true := by
  obtain ⟨w, hw, issuer, proof, abar, bbar, _, _, _, _, _, hd⟩ := readBbsVerifierInput_original read
  have we := Option.some.inj (hw.symm.trans parsed)
  subst w
  have de := Option.some.inj (hd.symm.trans provisioned)
  obtain ⟨w, hw, _, preimage⟩ := readBbsVerifierInput_wireCD7 read
  have we := Option.some.inj (hw.symm.trans parsed)
  subst w
  rw [de] at preimage
  have shape := readBbsVerifierInput_sourceShape ordered separate read
  apply (checkBbsVerifierInput_iff pair bp2 hash prepared).mpr
  constructor
  · simp only [Agm.Bbs.fs, Agm.Bbs.checks, decide_eq_true_eq]
    refine ⟨shape.generatorCount, shape.messageBound, shape.commitmentBound, shape.committedCount,
      shape.ordered, shape.challengeNonzero, shape.hiddenResponseCount, shape.commitmentIndexCount,
      shape.openingResponseCount, shape.indicesHidden, shape.abarNonzero, shape.bbarNonzero,
      shape.dNonzero, shape.commitmentsNonzero, shape.ehatNonzero, shape.r1hatNonzero,
      shape.r3hatNonzero, shape.hiddenResponsesNonzero, shape.openingResponsesNonzero, ?_⟩
    simpa only [issuer, abar, bbar] using pairing
  · rw [← preimage, proof]
    exact challenge

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.checkBbsVerifierInput_of_wireChecks

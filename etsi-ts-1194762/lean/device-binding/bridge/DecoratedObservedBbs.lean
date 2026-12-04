-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedAcceptedOperands
import DeviceBinding.BbsWireCheck

namespace DeviceBinding.AcceptedTranscript

open SharedShaReplay SharedShaXmd

set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {limbs coreCount L : Nat} {cfg : TransferConfig}
variable {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
variable {mapper : DisclosureScalarMap L} {envelope : Octets}
variable {r : RetainedPresentationEPH cfg request nonce scope mapper envelope input}
variable {generators : Socket.SigGens BlsG1 L} {pedersen : Socket.PedGens BlsG1}

/-- Native BBS preparation depends on the hash callback only at the
    configured issuer domain address. -/
theorem readBbsVerifierInput_domain_congr {f g : BbsHashToScalar}
    (agree : f bbsDomainDst (bbsDomainPayload r.selected.credential.issuerPk r.selected.credential.header generators) =
      g bbsDomainDst (bbsDomainPayload r.selected.credential.issuerPk r.selected.credential.header generators)) :
    readBbsVerifierInput r generators pedersen f = readBbsVerifierInput r generators pedersen g := by
  unfold readBbsVerifierInput
  rw [agree]

/-- The selected byte reader has already validated the registered
    generator list before producing its typed BBS inputs. -/
theorem readBbsVerifierInput_admitsGenerators {hashToScalar : BbsHashToScalar}
    {prepared : BbsVerifierInput} (read : readBbsVerifierInput r generators pedersen hashToScalar = some prepared) :
    ((generators.Q1 :: List.ofFn generators.H).all (fun point => point != 0 && point != generators.P1)) = true ∧
      (generators.Q1 :: List.ofFn generators.H).Nodup := by
  unfold readBbsVerifierInput at read
  dsimp only at read
  split at read
  · cases read
  · rename_i good
    have both := not_or.mp good
    exact ⟨by simpa using both.1, by simpa using both.2⟩

/-- The selected BBS check combines the already provisioned domain with
    the actual public scalar at the exact reconstructed CD7 input. -/
theorem checkBbsVerifierInput_of_observedWireChecks {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq GT] {configured : BbsHashToScalar} {prepared : BbsVerifierInput}
    (ordered : ((List.ofFn request.layout.indexes).map Fin.val).Pairwise (· < ·))
    (separate : ∀ i, request.layout.indexes i ∉ scope.disclosureIndexes)
    (read : readBbsVerifierInput r generators pedersen configured = some prepared)
    {words : BbsProofWords (L - r.credential.disclosed.length) coreCount}
    (parsed : readBbsProofWords L r.credential.disclosed.length coreCount r.credential.bbsProof = some words)
    {domain : BLSScalar}
    (provisioned : configured bbsDomainDst
      (bbsDomainPayload r.selected.credential.issuerPk r.selected.credential.header generators) = some domain)
    (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (pairing : pair (words.firstPoints 0) r.retained.2.issuer = pair (words.firstPoints 1) bp2)
    (table : ByteArray → BindingDigest)
    (challenge : bbsChallengeReplyAt table
      (canonicalCD7.challengePreimage serializeG1 (wireCD7Inputs generators pedersen domain
        r.credentialMatch.disclosures request.layout.indexes words (framePresentationHeader (octets nonce) scope.context))) =
      words.nativeProof.c) :
    checkBbsVerifierInput pair bp2
      (fun dst message => if dst = bbsChallengeDst then some (bbsChallengeReplyAt table message) else none) prepared = true := by
  let observed : BbsHashToScalar := fun dst message =>
    if dst = bbsChallengeDst then some (bbsChallengeReplyAt table message) else none
  let combined : BbsHashToScalar := fun dst message =>
    if dst = bbsDomainDst then configured dst message else observed dst message
  have domainReply (message : Octets) : combined bbsDomainDst message = configured bbsDomainDst message := by
    simp [combined]
  have challenges (message : Octets) : combined bbsChallengeDst message = observed bbsChallengeDst message := by
    have distinct : bbsChallengeDst ≠ bbsDomainDst := by decide
    simp [combined, distinct]
  have preparedRead : readBbsVerifierInput r generators pedersen combined = some prepared := by
    rw [readBbsVerifierInput_domain_congr (domainReply _)]
    exact read
  have checked := checkBbsVerifierInput_of_wireChecks ordered separate preparedRead parsed
    ((domainReply _).trans provisioned) pair bp2 pairing
    ((challenges _).trans (congrArg some challenge))
  obtain ⟨accepted, observedWord⟩ := (checkBbsVerifierInput_iff pair bp2 combined prepared).mp checked
  exact (checkBbsVerifierInput_iff pair bp2 observed prepared).mpr
    ⟨accepted, (challenges _).symm.trans observedWord⟩

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.readBbsVerifierInput_domain_congr
#print axioms DeviceBinding.AcceptedTranscript.checkBbsVerifierInput_of_observedWireChecks

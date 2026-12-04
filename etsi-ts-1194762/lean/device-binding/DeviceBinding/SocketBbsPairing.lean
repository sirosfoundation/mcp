-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnnexRequestRegistration

namespace DeviceBinding.AcceptedTranscript

/-- Interpret the source pairing primitives on admitted original operands.
    Source target-group multiplication is target additive-group addition. -/
structure BlsPairingInterpretation (SourceG1 SourceG2 SourceGT GT : Type)
    [AddCommGroup GT] [Module BLSScalar GT] where
  g1 : SourceG1 → BlsG1
  g2 : SourceG2 → BlsG2
  gt : SourceGT → GT
  g2Neg : SourceG2 → SourceG2
  sourceBP2 : SourceG2
  gtMul : SourceGT → SourceGT → SourceGT
  gtIdentity : SourceGT
  sourcePair : SourceG1 → SourceG2 → SourceGT
  pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT
  mapNeg : ∀ q, g2 (g2Neg q) = -g2 q
  mapMul : ∀ x y, gt (gtMul x y) = gt x + gt y
  mapIdentity : gt gtIdentity = 0
  mapPair : ∀ p q, gt (sourcePair p q) = pair (g1 p) (g2 q)

namespace BlsPairingInterpretation

variable {SourceG1 SourceG2 SourceGT GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
  (src : BlsPairingInterpretation SourceG1 SourceG2 SourceGT GT)

/-- The product and identity exactly as used by ACL2's `cd7-pairing-ok`. -/
def sourceCheck (Abar Bbar : SourceG1) (issuer : SourceG2) : Prop :=
  src.gtMul (src.sourcePair Abar issuer) (src.sourcePair Bbar (src.g2Neg src.sourceBP2)) = src.gtIdentity

/-- The selected source product gives the linear pairing equality used by
    `Agm.Bbs.checks`. -/
theorem pairing_of_sourceCheck {Abar Bbar : SourceG1} {issuer : SourceG2}
    (hSource : src.sourceCheck Abar Bbar issuer) :
    src.pair (src.g1 Abar) (src.g2 issuer) = src.pair (src.g1 Bbar) (src.g2 src.sourceBP2) := by
  have h := congrArg src.gt hSource
  simp only [src.mapMul, src.mapPair, src.mapNeg, src.mapIdentity, map_neg, ← sub_eq_add_neg,
    sub_eq_zero] at h
  exact h

end BlsPairingInterpretation

/-- Relate the admitted source points to the exact original BBS proof and
    selected issuer words already consumed by the ordinary registered reader. -/
structure RegisteredBbsPairingAgreement {SourceG1 SourceG2 SourceGT GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT] {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
    (wire : CanonicalSelectedBbsReadback r envelope input)
    (src : BlsPairingInterpretation SourceG1 SourceG2 SourceGT GT)
    (Abar Bbar : SourceG1) (issuer : SourceG2) (bp2 : BlsG2) : Prop where
  abar : src.g1 Abar = wire.words.firstPoints 0
  bbar : src.g1 Bbar = wire.words.firstPoints 1
  issuer : src.g2 issuer = r.issuer
  bp2 : src.g2 src.sourceBP2 = bp2

/-- The real accepted source pairing supplies the pairing clause on the same
    registered reader result, with the original selected issuer and proof. -/
theorem readRegisteredBbsEphOutput_bbsPairing_of_source {SourceG1 SourceG2 SourceGT GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT] {limbs coreCount L : Nat}
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {input : ByteArray}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (frame : CanonicalSelectedEphFrame wire)
    (src : BlsPairingInterpretation SourceG1 SourceG2 SourceGT GT)
    (Abar Bbar : SourceG1) (issuer : SourceG2) (bp2 : BlsG2)
    (agreement : RegisteredBbsPairingAgreement wire src Abar Bbar issuer bp2)
    (hSource : src.sourceCheck Abar Bbar issuer)
    (domain : BLSScalar)
    (hGenerators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (hDomain : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) = some domain) :
    ∃ output : BbsEphOutput registration.native,
      readRegisteredBbsEphOutput base request envelope input = some ⟨registration, output⟩ ∧
      output.envelope = envelope ∧ output.presentation = input ∧
      output.retained.selected = wire.selected ∧ output.retained.plugin = wire.plugin ∧
      output.bbs.issuer = base.issuer ∧ output.bbs.proof = wire.words.nativeProof ∧
      output.bbs.statement.cidx = (List.ofFn base.layout.layout.indexes).map Fin.val ∧
      output.bbs.statement.C = List.ofFn wire.words.commitments ∧
      output.bbs.statement.ctx = framePresentationHeader (octets request.nonce) base.scope.context ∧
      output.retained.retained.2.statement.val = frame.message ∧
      output.retained.retained.2.wire.proof = bytes wire.plugin.proof ∧
      src.pair output.bbs.statement.Abar output.bbs.issuer = src.pair output.bbs.statement.Bbar bp2 := by
  obtain ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, hA, hB, _, hC,
    hIndexes, hContext, hMessage, hProof, _, _, _, _⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames registration wire frame domain hGenerators hDomain
  have hIssuerPoint : src.g2 issuer = base.issuer := agreement.issuer
  have hPairing := src.pairing_of_sourceCheck hSource
  rw [agreement.abar, agreement.bbar, hIssuerPoint, agreement.bp2, ← hA, ← hB, ← hIssuer] at hPairing
  exact ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, hIndexes, hC, hContext,
    hMessage, hProof, hPairing⟩

end DeviceBinding.AcceptedTranscript

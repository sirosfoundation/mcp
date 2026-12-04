-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsSourceChecks

namespace DeviceBinding.AcceptedTranscript

/-- Fixed interpretation of the original BBS suite for a registered message
count. Its ordered source points come from the suite's generator calls. -/
structure FixedSourceBbsSuite (E1 E2 SourceGT GT : Type) (L : Nat)
    [AddCommGroup GT] [Module BLSScalar GT] where
  arithmetic : CD7RecomputeInterpretation E1
  pairing : BlsPairingInterpretation E1 E2 SourceGT GT
  sameE1 : pairing.g1 = arithmetic.point
  e1Octets : E1 → Octets
  e2Octets : E2 → Octets
  e1Codec : ∀ p, e1Octets p = serializeG1 (arithmetic.point p)
  e1Nonidentity : ∀ p, p ≠ arithmetic.identity → (arithmetic.point p).val ≠ 0
  e2Codec : ∀ p, e2Octets p = octets (encodeBlsG2Point (pairing.g2 p).val)
  signatureGenerators : Socket.SigGens E1 L
  commitmentGenerators : Socket.PedGens E1

namespace FixedSourceBbsSuite

variable {E1 E2 SourceGT GT : Type} {L : Nat} [AddCommGroup GT] [Module BLSScalar GT]

variable (suite : FixedSourceBbsSuite E1 E2 SourceGT GT L)

def nativeGenerators : Socket.SigGens BlsG1 L :=
  ⟨suite.arithmetic.point suite.signatureGenerators.P1,
    suite.arithmetic.point suite.signatureGenerators.Q1,
    suite.arithmetic.point ∘ suite.signatureGenerators.H⟩

def nativePedersen : Socket.PedGens BlsG1 :=
  ⟨suite.arithmetic.point suite.commitmentGenerators.Y0,
    suite.arithmetic.point suite.commitmentGenerators.Y1⟩

def bp2 : BlsG2 := suite.pairing.g2 suite.pairing.sourceBP2

/-- The successful source A.6.2.3 payload with the original compressed E2
key, the ordered Q1/H generator encodings and the registered header. -/
def sourceDomainPayload (issuer : E2) (header : Octets) : Octets :=
  suite.e2Octets issuer ++ frameUint 8 L ++ suite.e1Octets suite.signatureGenerators.Q1 ++
    (List.ofFn suite.signatureGenerators.H).flatMap suite.e1Octets ++ bbsApiId ++
    frameUint 8 header.length ++ header

/-- The source computes the issuer domain from the same raw primitive table
used by the selected challenge and the device checks. -/
def sourceDomain (table : ByteArray → BindingDigest) (issuer : E2) (header : Octets) : Nat :=
  SharedShaXmd.sourceFixedExpand (fun key => table (bytes key)) (suite.sourceDomainPayload issuer header)
    bbsDomainDst % blsOrder

/-- Match registration by the independent issuer wire and the two public
ordered generator sets. The pairing and its base come from the suite. -/
structure Registered {limbs committed : Nat} (base : BbsEphRequest limbs committed L) (issuer : E2) : Prop where
  key : suite.e2Octets issuer = base.scope.issuerKey
  generators : suite.nativeGenerators = base.generators
  pedersen : suite.nativePedersen = base.pedersen

private theorem point_eq_of_word (p : E1) (q : BlsG1)
    (word : suite.e1Octets p = serializeG1 q) : suite.arithmetic.point p = q := by
  have mapped := readBlsG1_encode (allowIdentity := true) (suite.arithmetic.point p) (by simp)
  have decoded := readBlsG1_encode (allowIdentity := true) q (by simp)
  have encoded := congrArg bytes ((suite.e1Codec p).symm.trans word)
  simp only [serializeG1,bytes_octets] at encoded
  rw [encoded] at mapped
  exact Option.some.inj (mapped.symm.trans decoded)

/-- The static source suite registration follows from the actual original
issuer word and the ordered generator words installed in the native registry. -/
theorem Registered.of_words {limbs committed : Nat} {base : BbsEphRequest limbs committed L} {issuer : E2}
    (key : suite.e2Octets issuer = base.scope.issuerKey)
    (p1 : suite.e1Octets suite.signatureGenerators.P1 = serializeG1 base.generators.P1)
    (q1 : suite.e1Octets suite.signatureGenerators.Q1 = serializeG1 base.generators.Q1)
    (hs : ∀ i, suite.e1Octets (suite.signatureGenerators.H i) = serializeG1 (base.generators.H i))
    (y0 : suite.e1Octets suite.commitmentGenerators.Y0 = serializeG1 base.pedersen.Y0)
    (y1 : suite.e1Octets suite.commitmentGenerators.Y1 = serializeG1 base.pedersen.Y1) :
    suite.Registered base issuer := by
  refine ⟨key,?_,?_⟩
  · have H : suite.arithmetic.point ∘ suite.signatureGenerators.H = base.generators.H :=
      funext fun i => suite.point_eq_of_word _ _ (hs i)
    unfold nativeGenerators
    rw [suite.point_eq_of_word _ _ p1,suite.point_eq_of_word _ _ q1,H]
  · unfold nativePedersen
    rw [suite.point_eq_of_word _ _ y0,suite.point_eq_of_word _ _ y1]

/-- The fixed codec reads every admitted original nonidentity E1 word. -/
theorem readProofPoint (p : E1) (nonidentity : p ≠ suite.arithmetic.identity) :
    readBlsG1 false (bytes (suite.e1Octets p)) = some (suite.arithmetic.point p) := by
  rw [suite.e1Codec,serializeG1,bytes_octets]
  exact readBlsG1_encode _ (fun _ => suite.e1Nonidentity p nonidentity)

/-- The fixed source codec and the actual scope read select the same E2
point. There is no separate per-presentation issuer interpretation. -/
theorem Registered.issuer_eq {limbs committed : Nat} {base : BbsEphRequest limbs committed L} {issuer : E2}
    (registered : suite.Registered base issuer)
    (reader : readBlsIssuerKey (bytes base.scope.issuerKey) = some base.issuer) :
    suite.pairing.g2 issuer = base.issuer := by
  have actual := registered.key
  rw [suite.e2Codec] at actual
  rw [← actual,bytes_octets] at reader
  exact (readBlsIssuerKey_eq_of_encode reader).symm

/-- The exact static source registration assembles the domain message
consumed by the native configured issuer. -/
theorem Registered.domainPayload_eq {limbs committed : Nat} {base : BbsEphRequest limbs committed L} {issuer : E2}
    (registered : suite.Registered base issuer) (header : Octets)
    (originalHeader : header = frameCredentialHeader L base.scope.issuerSchema) :
    suite.sourceDomainPayload issuer header = bbsDomainPayload base.scope.issuerKey
      (frameCredentialHeader L base.scope.issuerSchema) base.generators := by
  rw [← registered.generators,← originalHeader]
  have encode : suite.e1Octets = fun p => serializeG1 (suite.arithmetic.point p) := funext suite.e1Codec
  simp only [sourceDomainPayload,bbsDomainPayload,registered.key,nativeGenerators,encode,
    ← List.map_ofFn,List.flatMap_map]

private theorem octets_bytes (input : Octets) : octets (bytes input) = input := by
  simp [octets,bytes]

/-- The exact original issuer bytes and E1 generator words determine the
same setup reply before issuance and in every selected source preparation. -/
theorem Registered.sourceDomain_eq {limbs committed : Nat} {base : BbsEphRequest limbs committed L} {issuer : E2}
    (registered : suite.Registered base issuer) (header : Octets)
    (originalHeader : header = frameCredentialHeader L base.scope.issuerSchema)
    (table : ByteArray → BindingDigest) :
    suite.sourceDomain table issuer header = bbsScalarView
      (SharedShaXmd.toFieldWord (SharedShaXmd.fixedExpand table
        (bytes (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators))
        (bytes bbsDomainDst))) := by
  unfold sourceDomain bbsScalarView
  rw [registered.domainPayload_eq suite header originalHeader]
  have exactReads := SharedShaXmd.fixedExpand_sourceWords (fun key => table (bytes key))
    (bytes (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators))
    (bytes bbsDomainDst)
  simp only [bytes_octets,octets_bytes] at exactReads
  rw [exactReads]
  rfl

/-- The exact original ordered source generators give the native CD7
registration fields on the same static source-to-native suite. -/
theorem Registered.generatorRows_eq {limbs committed undisclosed : Nat}
    {base : BbsEphRequest limbs committed L} {issuer : E2}
    (registered : suite.Registered base issuer) (rows : CD7SourceRows E1 L undisclosed committed)
    (originalSignature : rows.generators = suite.signatureGenerators)
    (originalPedersen : rows.pedersen = suite.commitmentGenerators) :
    rows.nativeGenerators suite.arithmetic.point = base.generators ∧
      rows.nativePedersen suite.arithmetic.point = base.pedersen := by
  constructor
  · simpa only [CD7SourceRows.nativeGenerators,originalSignature,nativeGenerators] using registered.generators
  · simpa only [CD7SourceRows.nativePedersen,originalPedersen,nativePedersen] using registered.pedersen

/-- The selected preparation uses the original source domain once the
issuer's configured read has the scalar produced by the setup call. -/
theorem Registered.output_domain {limbs committed : Nat} {base : BbsEphRequest limbs committed L} {issuer : E2}
    (registered : suite.Registered base issuer) (out : BbsEphOutput base)
    (header : Octets) (originalHeader : header = frameCredentialHeader L base.scope.issuerSchema)
    (table : ByteArray → BindingDigest)
    (setup : base.hashToScalar bbsDomainDst
      (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
        some (bbsScalarView (SharedShaXmd.toFieldWord (SharedShaXmd.fixedExpand table
          (bytes (bbsDomainPayload base.scope.issuerKey
            (frameCredentialHeader L base.scope.issuerSchema) base.generators)) (bytes bbsDomainDst))) : BLSScalar)) :
    out.bbs.statement.domain.val = suite.sourceDomain table issuer header := by
  rw [← registered.sourceDomain_eq suite header originalHeader table] at setup
  have actual := (out.configuredDomain_eq_iff _).mp setup
  rw [actual,ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

end FixedSourceBbsSuite

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.FixedSourceBbsSuite.Registered.issuer_eq
#print axioms DeviceBinding.AcceptedTranscript.FixedSourceBbsSuite.Registered.sourceDomain_eq
#print axioms DeviceBinding.AcceptedTranscript.FixedSourceBbsSuite.Registered.of_words
#print axioms DeviceBinding.AcceptedTranscript.FixedSourceBbsSuite.Registered.output_domain

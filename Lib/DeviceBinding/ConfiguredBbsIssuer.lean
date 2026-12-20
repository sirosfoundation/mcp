-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RawOutputBoundPremises

namespace DeviceBinding.AcceptedTranscript

open OracleComp Socket

private theorem octets_bytes (input : Octets) : octets (bytes input) = input := by
  simp [octets, bytes]

/-- Only issuer inputs shared by issuance and the registered BBS preparation.
    The nonce and presentation fields are outside this issuer setup. -/
structure BbsIssuerSetup (L : Nat) where
  bp2 : BlsG2
  generators : SigGens BlsG1 L
  schema : Octets
  hashToScalar : BbsHashToScalar

def BbsIssuerSetup.domainAt {L : Nat} (setup : BbsIssuerSetup L) (point : BlsG2) : Option BLSScalar :=
  setup.hashToScalar bbsDomainDst
    (bbsDomainPayload (octets (encodeBlsG2Point point.val)) (frameCredentialHeader L setup.schema) setup.generators)

def BbsEphRequest.issuerSetup {limbs coreCount L : Nat} (r : BbsEphRequest limbs coreCount L) (bp2 : BlsG2) :
    BbsIssuerSetup L :=
  ⟨bp2, r.generators, r.scope.issuerSchema, r.hashToScalar⟩

/-- A public issuer key with the checked answer at its canonical domain
    address. The hash callback may refuse at other inputs. -/
structure ConfiguredBbsPublicKey {L : Nat} (setup : BbsIssuerSetup L) where
  point : BlsG2
  nonidentity : point.val ≠ 0
  domain : BLSScalar
  domainRead : setup.domainAt point = some domain

def ConfiguredBbsPublicKey.wire {L : Nat} {setup : BbsIssuerSetup L}
    (key : ConfiguredBbsPublicKey setup) : Octets :=
  octets (encodeBlsG2Point key.point.val)

theorem ConfiguredBbsPublicKey.read_wire {L : Nat} {setup : BbsIssuerSetup L}
    (key : ConfiguredBbsPublicKey setup) : readBlsIssuerKey (bytes key.wire) = some key.point := by
  rw [ConfiguredBbsPublicKey.wire, bytes_octets]
  exact readBlsIssuerKey_encode key.point key.nonidentity

/-- The extra domain field does not alter public-key equality. The same
    point in one setup has only one answer at its canonical domain address. -/
theorem ConfiguredBbsPublicKey.eq_iff_point {L : Nat} {setup : BbsIssuerSetup L}
    {a b : ConfiguredBbsPublicKey setup} : a = b ↔ a.point = b.point := by
  constructor
  · exact congrArg ConfiguredBbsPublicKey.point
  cases a with
  | mk point nonidentity domain domainRead =>
    cases b with
    | mk other otherNonidentity otherDomain otherRead =>
      intro pointEq
      change point = other at pointEq
      subst other
      have domainEq := Option.some.inj (domainRead.symm.trans otherRead)
      subst otherDomain
      rfl

/-- The signer supplies its scalar. The public point is determined by this
    scalar and the setup's pairing base. -/
structure ConfiguredBbsSigningKey {L : Nat} (setup : BbsIssuerSetup L) where
  scalar : BLSScalar
  nonidentity : (scalar • setup.bp2 : BlsG2).val ≠ 0
  domain : BLSScalar
  domainRead : setup.domainAt (scalar • setup.bp2) = some domain

def ConfiguredBbsSigningKey.publicKey {L : Nat} {setup : BbsIssuerSetup L}
    (key : ConfiguredBbsSigningKey setup) : ConfiguredBbsPublicKey setup :=
  ⟨key.scalar • setup.bp2, key.nonidentity, key.domain, key.domainRead⟩

/-- Provision a supplied issuer scalar through the same BLS and domain
    operations. Identity keys and refused domain hashes give no key. -/
def BbsIssuerSetup.provisionKey {L : Nat} (setup : BbsIssuerSetup L) (scalar : BLSScalar) :
    Option (ConfiguredBbsSigningKey setup) :=
  if nonidentity : (scalar • setup.bp2 : BlsG2).val ≠ 0 then
    match h : setup.domainAt (scalar • setup.bp2) with
    | some domain => some ⟨scalar, nonidentity, domain, h⟩
    | none => none
  else none

theorem BbsIssuerSetup.provisionKey_of_domain {L : Nat} (setup : BbsIssuerSetup L)
    (scalar : BLSScalar) (nonidentity : (scalar • setup.bp2 : BlsG2).val ≠ 0) {domain : BLSScalar}
    (read : setup.domainAt (scalar • setup.bp2) = some domain) :
    setup.provisionKey scalar = some ⟨scalar, nonidentity, domain, read⟩ := by
  unfold BbsIssuerSetup.provisionKey
  split
  · split
    next found h => cases Option.some.inj (h.symm.trans read); rfl
    next h => rw [read] at h; cases h
  · contradiction

/-- Give the model the actual key-generation law and signing operation.
    Its public-key and domain projections use the same checked setup as
    the registered reader. -/
def BbsIssuerSetup.issuerModel {K : Type} {L : Nat} (setup : BbsIssuerSetup L)
    (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey setup)
    (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar)) :
    Issuer BLSScalar BlsG1 L where
  K := K
  keyGen := keyGen
  PK := ConfiguredBbsPublicKey setup
  pk k := (key k).publicKey
  sk k := (key k).scalar
  dom pub := pub.domain
  sign := sign

/-- The public key decoded from the configured issuer bytes is the same key
    as the one supplied to the actual native pairing verifier. -/
theorem BbsEphOutput.configuredIssuerRead {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) :
    readBlsIssuerKey (bytes r.scope.issuerKey) = some r.issuer := by
  obtain ⟨_, _, hIssuer, _⟩ := readBbsVerifierInput_original o.bbsRead
  exact o.retained.read_scopeIssuer.trans (congrArg some (hIssuer.symm.trans o.issuer))

/-- The exact public byte commitment for an independently produced key.
    The reader certifies the concrete point via its canonical G2 encoding. -/
theorem BbsEphOutput.configuredIssuer_encoding_iff {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) (point : BlsG2) :
    bytes r.scope.issuerKey = encodeBlsG2Point point.val ↔ r.issuer = point := by
  constructor
  · intro encode
    have read := o.configuredIssuerRead
    rw [encode] at read
    exact readBlsIssuerKey_eq_of_encode read
  · intro key
    rw [← key]
    exact (readBlsIssuerKey_checked o.configuredIssuerRead).1.symm

/-- The actual registered reader supplies a nonidentity public key and its
    configured scalar domain. -/
def BbsEphOutput.configuredPublicKey {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) (bp2 : BlsG2) :
    ConfiguredBbsPublicKey (r.issuerSetup bp2) where
  point := r.issuer
  nonidentity := (readBlsIssuerKey_checked o.configuredIssuerRead).2.1
  domain := o.bbs.statement.domain
  domainRead := by
    unfold BbsEphRequest.issuerSetup BbsIssuerSetup.domainAt
    dsimp only
    rw [(readBlsIssuerKey_checked o.configuredIssuerRead).1, octets_bytes]
    exact o.configuredDomainReply

theorem BbsEphOutput.configuredPublicKey_wire {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) (bp2 : BlsG2) :
    (o.configuredPublicKey bp2).wire = r.scope.issuerKey := by
  unfold ConfiguredBbsPublicKey.wire BbsEphOutput.configuredPublicKey
  rw [(readBlsIssuerKey_checked o.configuredIssuerRead).1, octets_bytes]

/-- At setup the caller's signing scalar may be provisioned by comparing
    its canonical public bytes with the registered key. The reader supplies
    the sole domain value used by the issuer model. -/
def BbsEphOutput.configuredSigningKey {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) (bp2 : BlsG2) (scalar : BLSScalar)
    (keyBytes : bytes r.scope.issuerKey = encodeBlsG2Point (scalar • bp2 : BlsG2).val) :
    ConfiguredBbsSigningKey (r.issuerSetup bp2) := by
  have point := (o.configuredIssuer_encoding_iff (scalar • bp2)).mp keyBytes
  let pub := o.configuredPublicKey bp2
  exact ⟨scalar, point ▸ pub.nonidentity, pub.domain, point ▸ pub.domainRead⟩

/-- A separately supplied issuer-model domain agrees precisely when it
    equals the unique scalar returned at the configured issuer address. -/
theorem BbsEphOutput.configuredDomain_eq_iff {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) (domain : BLSScalar) :
    (r.hashToScalar bbsDomainDst
      (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators) =
      some domain) ↔ o.bbs.statement.domain = domain := by
  rw [o.configuredDomainReply, Option.some.injEq]

/-- The configured public key discharges the two issuer-side hypotheses of
    the native registered verifier at the actual successful read. -/
theorem BbsEphOutput.configuredIssuerModel_agrees {K : Type} {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) (bp2 : BlsG2)
    (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (r.issuerSetup bp2))
    (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar)) :
    let I := (r.issuerSetup bp2).issuerModel keyGen key sign
    let issuer := o.configuredPublicKey bp2
    (∀ k, issuer = I.pk k → r.issuer = I.sk k • bp2) ∧
    r.hashToScalar bbsDomainDst
      (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators) =
      some (I.dom issuer) := by
  refine ⟨?_, o.configuredDomainReply⟩
  intro k hk
  exact congrArg ConfiguredBbsPublicKey.point hk

/-- The selected issuer's key guard in the model is exactly equality
    of curve points for the verifier's configured issuer and the signer. -/
theorem BbsEphOutput.configuredIssuerModel_pk_iff {K : Type} {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) (bp2 : BlsG2)
    (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (r.issuerSetup bp2))
    (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar)) (k : K) :
    let I := (r.issuerSetup bp2).issuerModel keyGen key sign
    o.configuredPublicKey bp2 = I.pk k ↔ r.issuer = I.sk k • bp2 :=
  ConfiguredBbsPublicKey.eq_iff_point

section NativePort

open CanonicalFourSlot

variable {K Target : Type} {limbs coreCount L : Nat}
variable [AddCommGroup Target] [Module BLSScalar Target] [DecidableEq Target]
variable {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r)
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] Target) (bp2 : BlsG2)
variable (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (r.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (nondegenerate : ∀ point : BlsG1, pairing point bp2 = 0 → point = 0)
variable (otherScalar : Fin 2 → ScalarVerifierPort (BbsEphOutput r))
variable (otherPlugins : (i : Fin 2) → ScalarPluginPort (otherScalar i) r.pedersen)
variable (outsideChecks : BbsEphOutput r → Bool)

/-- Assemble the ordinary BBS and EPH ports using one genuine read as
    evidence of the configured issuer's public key and domain. -/
def BbsEphOutput.configuredNativeVerifier :
    PreNonceVerifier BlsG1 TomPoint (BbsEphOutput r) limbs coreCount L r.transfer
      ((r.issuerSetup bp2).issuerModel keyGen key sign) r.pedersen :=
  bbsEphPreNonceVerifier r pairing bp2 otherScalar (o.configuredPublicKey bp2)
    (o.configuredIssuerModel_agrees bp2 keyGen key sign).1 nondegenerate otherPlugins outsideChecks

/-- The selected domain of every actual reader output agrees with the
    issuer-model domain, using the same fixed header and generators. -/
theorem BbsEphOutput.configuredNativeVerifier_domOK (out : BbsEphOutput r) :
    let I := (r.issuerSetup bp2).issuerModel keyGen key sign
    let V := o.configuredNativeVerifier pairing bp2 keyGen key sign nondegenerate
      otherScalar otherPlugins outsideChecks
    V.core.domain ((V.scalar 0).statement out) = I.dom (V.core.pk ((V.scalar 0).statement out)) := by
  change out.bbs.statement.domain = o.bbs.statement.domain
  exact Option.some.inj (out.configuredDomainReply.symm.trans o.configuredDomainReply)

end NativePort

end DeviceBinding.AcceptedTranscript

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPublishedFixture

namespace DeviceBinding.AnonymousEnrollment.PublishedFixture

open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

variable {L width limbs N : Nat}

private theorem configuredScalar_ne_zero {setup : BbsIssuerSetup L} (key : ConfiguredBbsSigningKey setup) :
    key.scalar ≠ 0 := by
  intro zero
  exact key.nonidentity (by rw [zero, zero_smul]; rfl)

/-- The issuer returns the exact supplied signature from its full-message
equation. The denominator guard follows from the public point checked by
BBS verification. The source supplies the scalar reply for this message. -/
theorem checkedBbsSign_of_publicGuard (setup : BbsIssuerSetup L) (key : ConfiguredBbsSigningKey setup)
    (messages : Fin L → BLSScalar) (A : BlsG1) (e : BLSScalar)
    (expNonzero : e ≠ 0) (publicGuard : key.publicKey.point + e • setup.bp2 ≠ 0)
    (signature : SigEq setup.generators key.domain key.scalar messages A e) :
    checkedBbsSign setup.generators key.domain key.scalar e messages = some (A,e) := by
  obtain ⟨nonidentity,eq⟩ := signature
  have guard : key.scalar + e ≠ 0 := by
    intro zero
    apply publicGuard
    change key.scalar • setup.bp2 + e • setup.bp2 = 0
    rw [← add_smul, zero, zero_smul]
  have numerator : Bm setup.generators key.domain messages ≠ 0 := by
    rw [← eq]
    exact smul_ne_zero guard nonidentity
  have core := checkedBbsSign_success setup.generators key.domain key.scalar e messages
    (configuredScalar_ne_zero key) expNonzero guard numerator
  have exactPoint : (key.scalar + e)⁻¹ • Bm setup.generators key.domain messages = A := by
    rw [← eq, smul_smul, inv_mul_cancel₀ guard, one_smul]
  exact core.1.trans (congrArg (fun point => some (point,e)) exactPoint)

/-- Honest BBS first points have the issuer-scalar relation at the same
credential. No pairing evaluator or challenge reply is needed here. -/
theorem honestBbsFirst_issuerScalar (generators : SigGens BlsG1 L)
    (domain x e : BLSScalar) (messages : Fin L → BLSScalar) (A Abar Bbar D : BlsG1)
    (r₁ r₂ : BLSScalar) (issued : SigEq generators domain x messages A e)
    (a : Abar = (r₁*r₂) • A) (d : D = r₂ • Bm generators domain messages)
    (b : Bbar = r₁ • D - e • Abar) :
    x • Abar = Bbar := by
  rw [b, d, a, ← issued.2, smul_smul r₁ r₂, smul_comm (r₁*r₂) (x+e), add_smul, add_sub_cancel_right]

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)

/-- The pairing check of the actual retained BBS proof follows from the
same signed message vector used by issuance and its three honest first
points. The successful native parser supplies the remaining BBS guards. -/
theorem bbsChecks_of_honestFirst {base : BbsEphRequest limbs N L}
    (key : ConfiguredBbsSigningKey (base.issuerSetup bp2))
    (issuer : key.publicKey.point = base.issuer) (out : BbsEphOutput base)
    (ordered : ((List.ofFn base.layout.layout.indexes).map Fin.val).Pairwise (· < ·))
    (separate : ∀ i, base.layout.layout.indexes i ∉ base.scope.disclosureIndexes)
    (A : BlsG1) (e r₁ r₂ : BLSScalar) (messages : Fin L → BLSScalar)
    (signature : SigEq base.generators key.domain key.scalar messages A e)
    (a : out.bbs.statement.Abar = (r₁*r₂) • A)
    (d : out.bbs.statement.D = r₂ • Bm base.generators key.domain messages)
    (b : out.bbs.statement.Bbar = r₁ • out.bbs.statement.D - e • out.bbs.statement.Abar) :
    (Agm.Bbs.fs ⟨pairing,bp2,out.bbs.issuer⟩).checks out.bbs.statement out.bbs.proof = true := by
  apply bbsChecks_of_issuerScalar pairing bp2 out ordered separate key.scalar
  · exact issuer.trans out.issuer.symm
  · exact honestBbsFirst_issuerScalar base.generators key.domain key.scalar e messages A _ _ _ r₁ r₂ signature a d b

variable {Nonce : Type} [SampleableType Nonce]

/-- Compose two exact guarded issuer returns, the native BBS pairing check,
and the fixed-table original byte verifier. The remaining wire obligations
are its exact envelope and dispatch, original public replies, and EPH. -/
theorem twoEnrollmentAccepted_of_honestAlgebra (base : BbsEphRequest limbs N L)
    (sch : Schema L width limbs) (other : Fin 2 → Fin L → BLSScalar)
    (key : ConfiguredBbsSigningKey (base.issuerSetup bp2)) (issuer : key.publicKey.point = base.issuer)
    (exponent : (Fin L → BLSScalar) → BLSScalar)
    (req : Profile → ConfiguredBbsPublicKey (base.issuerSetup bp2) → ByteArray → AnnexPresentationRequest)
    (encode : Nonce → ByteArray) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    {secrets : Fin 2 → EnrollmentSecret} (registry : Registry 2 0)
    (registered : register (honestPublicKey ∘ secrets) Fin.elim0 = some registry)
    (signature : Fin 2 → BlsG1 × BLSScalar)
    (sigEq : ∀ i, SigEq base.generators key.domain key.scalar
      (enrolledMessages sch (registry.publicKey (.inl i)) (other i)) (signature i).1 (signature i).2)
    (exponents : ∀ i, exponent (enrolledMessages sch (registry.publicKey (.inl i)) (other i)) = (signature i).2)
    (nonzero : ∀ i, (signature i).2 ≠ 0)
    (publicGuards : ∀ i, key.publicKey.point + (signature i).2 • bp2 ≠ 0)
    (nonce : Nonce) (sampled : nonce ∈ support ($ᵗ Nonce)) (wire : ByteArray) (envelope : Octets)
    (shape : let request := req .sharedBit key.publicKey (encode nonce)
      request.credentials.length = 1 ∧ request.plugins.length = 1 ∧ request.nonce = encode nonce)
    (mode : DeviceRegistrationMatches width limbs base.layout.params .sharedBit base.transfer)
    (reg : AnnexRequestRegistration base (req .sharedBit key.publicKey (encode nonce)))
    (out : BbsEphOutput reg.native)
    (rebuilt : singleDeviceEnvelope base wire = some envelope)
    (parsed : readRegisteredBbsEphOutput base (req .sharedBit key.publicKey (encode nonce)) envelope wire = some ⟨reg,out⟩)
    (ordered : ((List.ofFn base.layout.layout.indexes).map Fin.val).Pairwise (· < ·))
    (separate : ∀ i, base.layout.layout.indexes i ∉ base.scope.disclosureIndexes)
    (r₁ r₂ : BLSScalar)
    (a : out.bbs.statement.Abar = (r₁*r₂) • (signature 1).1)
    (d : out.bbs.statement.D = r₂ • Bm base.generators key.domain
      (enrolledMessages sch (registry.publicKey (.inl 1)) (other 1)))
    (b : out.bbs.statement.Bbar = r₁ • out.bbs.statement.D - (signature 1).2 • out.bbs.statement.Abar)
    (domain c : Nat) (inner : BindingDigest) (reply : DeviceAnswer .sharedBit limbs base.transfer.reps base.transfer.bc)
    (publicReads : evalVerifierReads sha shake (singleDevicePublicInputs (base := reg.native) .sharedBit
      (mode.2.2.2.1.challengeMax.trans (by decide : 128 ≤ 384)) out) = some (domain,c,inner,reply))
    (domainMatches : (domain : BLSScalar) = out.bbs.statement.domain)
    (challengeMatches : (c : BLSScalar) = out.bbs.proof.c)
    (eph : let device := out.retained.retained.2
      checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative inner)
        base.pedersen reply device.statement device.wire = true) :
    let I := configuredCoreIssuer (base.issuerSetup bp2) key exponent
    let read := fun profile pk n wire => singleDeviceMode1Reader base width pairing bp2 req profile pk (encode n) wire
    let wallet := fun (creds : Option (BlsG1 × BLSScalar) × Option (BlsG1 × BLSScalar)) (_ : Nonce) =>
      (pure (if creds.1.isSome && creds.2.isSome then wire else ByteArray.empty) : OracleComp (WalletClient 2) ByteArray)
    0 < Pr{let result ← (runOriginal I sch .sharedBit read (fun _ => pure Fin.elim0)
      (fun _ => issueBoth sch other) wallet)}[TwoEnrollmentAccepted result] := by
  intro I read wallet
  have signs (i : Fin 2) :
      I.sign () (enrolledMessages sch (registry.publicKey (.inl i)) (other i)) = some (signature i) := by
    let messages := enrolledMessages sch (registry.publicKey (.inl i)) (other i)
    change checkedBbsSign (base.issuerSetup bp2).generators key.domain key.scalar (exponent messages) messages = _
    rw [show exponent messages = (signature i).2 from exponents i]
    exact checkedBbsSign_of_publicGuard (base.issuerSetup bp2) key messages (signature i).1 (signature i).2
      (nonzero i) (publicGuards i) (sigEq i)
  have bbs : (Agm.Bbs.fs ⟨pairing,bp2,out.bbs.issuer⟩).checks out.bbs.statement out.bbs.proof = true :=
    bbsChecks_of_honestFirst pairing bp2 (base := reg.native) key issuer out ordered separate (signature 1).1
      (signature 1).2 r₁ r₂ _ (sigEq 1) a d b
  have verified := verifySingleDeviceWire_eval_of_checks base width pairing bp2 .sharedBit
    (req .sharedBit key.publicKey (encode nonce)) (encode nonce) envelope wire sha shake shape mode reg out parsed
      domain c inner reply publicReads domainMatches challengeMatches bbs eph
  have issuerSupported : () ∈ support I.keyGen := by
    change () ∈ support (pure () : ProbComp Unit)
    simp only [support_pure, Set.mem_singleton_iff]
  exact twoEnrollmentAccepted_singleDeviceWire base I sch other pairing bp2 req encode sha shake registry registered
    () issuerSupported _ _ (signs 0) (signs 1) nonce sampled wire envelope
      reg out rebuilt verified parsed

end DeviceBinding.AnonymousEnrollment.PublishedFixture

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSingleDeviceWireVerifier
import DeviceBinding.BbsWireShape

namespace DeviceBinding.AnonymousEnrollment.PublishedFixture

open OracleComp OracleSpec SharedShaXmd SharedShaReplay AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon

/-! Parameters of the published `001_device_binding_shared_bit.json` test
vector, with SHA-256 `a613679bf84379b5eacfea609aa686fca156b9acee7613134302e96b0c68d3f4`.
Alice uses the P-256 base point. Bob's test key is supplied as a witness. -/

noncomputable def keys (bob : EnrollmentSecret) (i : Fin 2) : EnrollmentSecret :=
  if i = 0 then ⟨1, one_ne_zero⟩ else bob

theorem keys_supported (bob : EnrollmentSecret) : keys bob ∈ support (sampleHonestKeys 2) :=
  mem_sampleHonestKeys (keys bob)

theorem keys_registered (bob : EnrollmentSecret) (different : (1 : P256Scalar) ≠ bob.val) :
    ∃ registry : Registry 2 0, register (honestPublicKey ∘ keys bob) Fin.elim0 = some registry := by
  apply twoKeys_register_of_distinct
  exact different

def schema : Schema 11 64 8 :=
  ⟨Or.inl rfl, fun i => ⟨i.val + 3, by omega⟩,
    fun a b h => Fin.ext (by
      have same := congrArg (fun i : Fin 11 => i.val) h
      change a.val + 3 = b.val + 3 at same
      exact Nat.add_right_cancel same), by decide⟩

def nonce : BindingDigest := ⟨0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f, by decide⟩

def encodeNonce (n : BindingDigest) : ByteArray := be 32 n.val

theorem nonce_supported : nonce ∈ support ($ᵗ BindingDigest) := mem_support_uniformSample _

theorem nonce_width : (encodeNonce nonce).size = 32 := be_size _ _

/-- For a test with a supplied issuer scalar, two point equations suffice
for the modeled pairing check. The BBS parser supplies the other guards. -/
theorem bbsChecks_of_issuerScalar {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2) (output : BbsEphOutput base)
    (ordered : ((List.ofFn base.layout.layout.indexes).map Fin.val).Pairwise (· < ·))
    (separate : ∀ i, base.layout.layout.indexes i ∉ base.scope.disclosureIndexes)
    (x : BLSScalar) (issuer : x • bp2 = output.bbs.issuer)
    (proof : x • output.bbs.statement.Abar = output.bbs.statement.Bbar) :
    (Agm.Bbs.fs ⟨pairing, bp2, output.bbs.issuer⟩).checks output.bbs.statement output.bbs.proof = true := by
  have shape := readBbsVerifierInput_sourceShape ordered separate output.bbsRead
  have pairingCheck : pairing output.bbs.statement.Abar output.bbs.issuer =
      pairing output.bbs.statement.Bbar bp2 := by
    rw [← issuer, ← proof, map_smul, map_smul, LinearMap.smul_apply]
  simp only [Agm.Bbs.fs, Agm.Bbs.checks, decide_eq_true_eq]
  exact ⟨shape.generatorCount, shape.messageBound, shape.commitmentBound, shape.committedCount,
    shape.ordered, shape.challengeNonzero, shape.hiddenResponseCount, shape.commitmentIndexCount,
    shape.openingResponseCount, shape.indicesHidden, shape.abarNonzero, shape.bbarNonzero,
    shape.dNonzero, shape.commitmentsNonzero, shape.ehatNonzero, shape.r1hatNonzero,
    shape.r3hatNonzero, shape.hiddenResponsesNonzero, shape.openingResponsesNonzero, pairingCheck⟩

end DeviceBinding.AnonymousEnrollment.PublishedFixture

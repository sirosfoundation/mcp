-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentAccountability

/-! # Alice and Bob on the same message

These are concrete tests of the recovery and freshness predicates, using
actual P-256 keys and verifying signatures. The retained acceptance views and
commitment openings are fixtures for the tests. Wire-level acceptance of
these fixtures is a separate obligation.
-/

namespace DeviceBinding.AnonymousEnrollment
open Socket

noncomputable section

set_option exponentiation.threshold 1024
private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

private def alice : Fin 2 := 0
private def bob : Fin 2 := 1

private def secret (who : Fin 2) : SharedShaReplay.AuxiliaryCommon.EnrollmentSecret :=
  if who = alice then ⟨1, one_ne_zero⟩ else ⟨2, by decide⟩

private theorem keysDistinct : (honestPublicKey (secret alice)).val ≠ (honestPublicKey (secret bob)).val := by
  intro same
  change (1 : P256Scalar) • p256Generator = (2 : P256Scalar) • p256Generator at same
  have zero : ((1 : P256Scalar) - 2) • p256Generator = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact same
  exact smul_ne_zero (show (1 : P256Scalar) - 2 ≠ 0 by decide) p256Generator_ne_zero zero

private def registry : Registry 2 0 where
  publicKey
    | .inl who => honestPublicKey (secret who)
    | .inr who => Fin.elim0 who
  distinct := by
    rintro (a | a) (b | b) same
    · congr
      fin_cases a <;> fin_cases b
      · rfl
      · exact (keysDistinct same).elim
      · exact (keysDistinct same.symm).elim
      · rfl
    · exact Fin.elim0 b
    · exact Fin.elim0 a
    · exact Fin.elim0 a

private def schema : Schema 4 128 4 := ⟨Or.inr (Or.inr rfl), id, fun _ _ h => h, by decide⟩

private def vector (who : Fin 2) (j : Fin 4) : BLSScalar :=
  ((registry.enrollment schema (.inl who)).issuedLimbs.getD j.val 0 : BLSScalar)

private def issuance (who : Fin 2) : Issuance registry schema where
  owner := .inl who
  record := ⟨(registry.publicKey (.inl who)).val, 0, vector who⟩
  publicKey_matches := rfl
  limbs_signed := by
    let enrolled := registry.enrollment schema (.inl who)
    have hlen : enrolled.issuedLimbs.length = 4 := enrolled.issued.2.1
    apply List.ext_getElem (by simpa only [List.length_ofFn] using hlen.symm)
    intro j _ hj
    rw [List.getElem_ofFn]
    change (↑(enrolled.issuedLimbs.getD j 0) : BLSScalar).val = _
    rw [List.getD_eq_getElem _ _ hj]
    exact ZMod.val_natCast_of_lt
      ((enrolled.issued.2.2.1 _ (List.getElem_mem hj)).trans (by decide))

private def message : ByteArray := ⟨#[0x41, 0x42]⟩

private def digest : BindingDigest := 0

private def h : P256Scalar := InnerDigestSigning.p256Representative digest

private noncomputable def signature (who : Fin 2) : Signing.Signature P256Scalar :=
  Signing.signatureFromNonce p256XModOrder p256Generator (secret who).val h 1

private theorem generatorX_ne_zero : p256XModOrder p256Generator ≠ 0 := by
  decide +kernel

private theorem nonceUsable (who : Fin 2) : Signing.NonceUsable p256XModOrder p256Generator (secret who).val h 1 := by
  have digestZero : h = 0 := rfl
  refine ⟨one_ne_zero, by rw [one_smul]; exact p256Generator_ne_zero, ?_, ?_⟩
  · simpa only [Signing.signatureFromNonce, one_smul] using generatorX_ne_zero
  · simpa only [Signing.signatureFromNonce, one_smul, digestZero, zero_add, div_one] using
      mul_ne_zero generatorX_ne_zero (secret who).property

variable {G1 : Type} [AddCommGroup G1] [Module BLSScalar G1]

private def acceptance (pg : PedGens G1) (who : Fin 2) : RetainedAcceptance G1 4 4 :=
  ⟨⟨⟨message, p256Generator⟩, 0, id, fun j => vector who j • pg.Y0⟩, digest⟩

private noncomputable def recovery (credential signer : Fin 2) : Recovery 4 4 :=
  ⟨vector credential, fun j => (vector credential j, 0), signature signer⟩

private def original (pg : PedGens G1) (credential : Fin 2) (logs : Logs 2) :
    Original schema Unit Unit G1 2 0 :=
  ⟨registry, [issuance alice, issuance bob], (), 0, .sharedBit, (), ⟨#[]⟩,
    some (acceptance pg credential), logs⟩

private theorem fits (pg : PedGens G1) (credential signer : Fin 2) :
    (acceptance pg credential).SignatureFits (issuance signer).record.publicKey (signature signer) := by
  refine ⟨?_, Signing.signatureFromNonce_valid _ _ _ _ _ (nonceUsable signer)⟩
  change Signing.verificationPoint p256Generator ((secret signer).val • p256Generator) h
    (signature signer) = p256Generator
  unfold signature
  simpa only [one_smul] using Signing.signatureFromNonce_point p256XModOrder p256Generator
    (secret signer).val h 1 (nonceUsable signer)

private theorem opens (pg : PedGens G1) (credential signer : Fin 2) :
    (recovery credential signer).OpensOriginal pg (acceptance pg credential) := by
  intro j
  exact ⟨by simp [Opens, acceptance, recovery], rfl⟩

private theorem ownExplanation (pg : PedGens G1) (who : Fin 2) (logs : Logs 2)
    (issued : issuance who ∈ [issuance alice, issuance bob]) :
    Explains pg (original pg who logs) (acceptance pg who) (recovery who who) (issuance who) :=
  ⟨rfl, rfl, rfl, issued, rfl, rfl, opens pg who who, fits pg who who⟩

private noncomputable def bobOnly : Logs 2 :=
  Logs.record (fun _ => []) bob message (some (signature bob))

/-- Bob presents the credential issued for his own point and has signed the
accepted message on his own handle. Recovery explains that presentation. -/
theorem bob_own_credential (pg : PedGens G1) :
    Explains pg (original pg bob bobOnly) (acceptance pg bob) (recovery bob bob) (issuance bob) ∧
      ¬ Signing.MessageFresh (bobOnly bob) message := by
  have explanation := ownExplanation pg bob bobOnly (by simp)
  have signed : (message, signature bob) ∈ bobOnly bob := by
    simp [bobOnly, Logs.record, Signing.advanceLog]
  exact ⟨explanation, fun fresh => fresh ⟨_, signed, rfl⟩⟩

/-- On the identical message and K, Bob's signature leaves Alice's original
message fresh and cannot explain the recovered Alice vector, even though its
openings fit. -/
theorem alice_credential_bob_signature (pg : PedGens G1) :
    Signing.MessageFresh (bobOnly alice) message ∧
      (recovery alice bob).OpensOriginal pg (acceptance pg alice) ∧
      ¬ Explained pg (original pg alice bobOnly) (recovery alice bob) := by
  refine ⟨?_, opens pg alice bob, ?_⟩
  · have other : alice ≠ bob := by decide
    rw [bobOnly, Logs.record_other _ other]
    simp [Signing.MessageFresh]
  · rintro ⟨a, entry, explanation⟩
    have sameView : a = acceptance pg alice := Option.some.inj explanation.retained.symm
    subst a
    have sameVector : entry.record.messages = (issuance alice).record.messages := explanation.fullVector
    have sameOwner := entry.owner_eq_of_messages_eq (issuance alice) sameVector
    have sameKey : entry.record.publicKey = (issuance alice).record.publicKey := by
      rw [entry.publicKey_matches, (issuance alice).publicKey_matches, sameOwner]
      rfl
    have aliceFits := explanation.signature
    rw [sameKey] at aliceFits
    exact keysDistinct (aliceFits.key_eq (fits pg alice bob))

/-- With the same accepted bytes, issuer domain and point, a successful signing
response from Alice clears freshness in Alice's own original history. -/
theorem alice_credential_alice_signature (pg : PedGens G1) :
    let logs := bobOnly.record alice message (some (signature alice))
    Explains pg (original pg alice logs) (acceptance pg alice) (recovery alice alice) (issuance alice) ∧
      ¬ RecoveredHonestFresh pg (original pg alice logs) (recovery alice alice) := by
  intro logs
  refine ⟨ownExplanation pg alice logs (by simp), ?_⟩
  rintro ⟨a, entry, who, explanation, honestOwner, fresh⟩
  have sameView : a = acceptance pg alice := Option.some.inj explanation.retained.symm
  subst a
  have sameVector : entry.record.messages = (issuance alice).record.messages := explanation.fullVector
  have sameOwner := entry.owner_eq_of_messages_eq (issuance alice) sameVector
  have eq : who = alice := Sum.inl.inj (honestOwner.symm.trans sameOwner)
  subst who
  exact fresh ⟨(message, signature alice), by simp [original, logs, Logs.record, Signing.advanceLog], rfl⟩

end

end DeviceBinding.AnonymousEnrollment

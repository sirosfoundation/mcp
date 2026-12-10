-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousCollisionReplay

/-! # Two honest devices signing the same public message

This positive control executes the actual randomized indexed signer. It checks
the history supplied to the freshness predicate independently of the verifier.
-/
namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private theorem randomized_response (d : EnrollmentSecret) (h : P256Scalar)
    {o : Option (Signing.Signature P256Scalar)}
    (supported : o ∈ support (Signing.randomizedSign p256XModOrder p256Generator d.val h)) :
    ∃ sig, o = some sig ∧ SignatureValid p256XModOrder p256Generator (honestPublicKey d).val h sig.1 sig.2 := by
  classical
  have pos := (by decide : 0 < p256Order - 9).trans_le (p256_usableNonces_lower d.val h d.property)
  rw [Fintype.card_coe] at pos
  rw [Signing.randomizedSign, dite_eq_left (Finset.card_pos.mp pos), mem_support_bind_iff] at supported
  obtain ⟨nonce,_,reply⟩ := supported
  have same := (mem_support_pure_iff ..).mp reply
  subst o
  exact ⟨_,rfl,Signing.signatureFromNonce_valid _ _ _ _ _ (Finset.mem_filter.mp nonce.property).2⟩

/-- For any fixed public tables, Bob receives a valid signature and only
Bob loses freshness for those bytes. Both histories start empty. -/
theorem bobSigns_aliceFresh (keys : Fin 2 → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (message : ByteArray) :
    ∀ z ∈ support (fixedPublic sha shake
      (runWallet keys ((WalletClient 2).query (.inl (.inr (1,message)))) (fun _ => []))),
    ∃ sig, z.1 = some sig ∧ SignatureValid p256XModOrder p256Generator (honestPublicKey (keys 1)).val
      (InnerDigestSigning.p256Representative (sha message)) sig.1 sig.2 ∧
      Signing.MessageFresh (z.2 0) message ∧ ¬ Signing.MessageFresh (z.2 1) message := by
  intro z hz
  simp only [runWallet,simulateQ_spec_query, fixedPublic_sign, support_map, Set.mem_image] at hz
  obtain ⟨answer,ha,rfl⟩ := hz
  simp only [Signing.signingImpl, StateT.run, mem_support_bind_iff] at ha
  obtain ⟨o,ho,hist⟩ := ha
  obtain ⟨sig,rfl,valid⟩ := randomized_response _ _ ho
  have eq := (mem_support_pure_iff ..).mp hist
  subst answer
  exact ⟨sig,rfl,valid,by simp [Signing.MessageFresh],
    by simp [Signing.MessageFresh]⟩

end DeviceBinding.AnonymousEnrollment

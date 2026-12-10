-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousTwoKeyHistory

/-! # Reachability of two separate honest signing histories -/
namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

theorem mem_sampleHonestKeys {n : Nat} (keys : Fin n → EnrollmentSecret) :
    keys ∈ support (sampleHonestKeys n) := by
  induction n with
  | zero =>
    apply (mem_support_pure_iff ..).2
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [sampleHonestKeys, mem_support_bind_iff]
    refine ⟨keys 0, ?_, ?_⟩
    · simp [Signing.sampleSigningKey]
    · rw [mem_support_bind_iff]
      refine ⟨fun i => keys i.succ, ih _, (mem_support_pure_iff ..).2 ?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

private noncomputable def distinctKeys (i : Fin 2) : EnrollmentSecret :=
  if i = 0 then ⟨1,one_ne_zero⟩ else ⟨2,by decide⟩
private theorem distinctExample :
    Function.Injective (fun i : Fin 2 => (honestPublicKey (distinctKeys i)).val) := by
  intro x y same
  have zero : ((distinctKeys x).val - (distinctKeys y).val) • p256Generator = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact same
  have eq := sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right p256Generator_ne_zero)
  have ne : (1 : P256Scalar) ≠ 2 := by decide
  fin_cases x <;> fin_cases y <;> first | rfl | (norm_num [distinctKeys] at eq; first | exact (ne eq).elim | exact (ne eq.symm).elim)

/-- Two distinct public keys are reachable before the duplicate guard. In
a supported run Bob returns a real signature, and Alice retains freshness. -/
theorem reachableRegisteredTwoKeyHistory (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (message : ByteArray) :
    ∃ (keys : Fin 2 → EnrollmentSecret) (registry : Registry 2 0)
      (sig : Signing.Signature P256Scalar) (logs : Logs 2),
      keys ∈ support (sampleHonestKeys 2) ∧
      register (honestPublicKey ∘ keys) Fin.elim0 = some registry ∧
      (some sig,logs) ∈ support (fixedPublic sha shake
        (runWallet keys ((WalletClient 2).query (.inl (.inr (1,message)))) (fun _ => []))) ∧
      SignatureValid p256XModOrder p256Generator (honestPublicKey (keys 1)).val
        (InnerDigestSigning.p256Representative (sha message)) sig.1 sig.2 ∧
      Signing.MessageFresh (logs 0) message ∧ ¬ Signing.MessageFresh (logs 1) message := by
  classical
  have inj : Function.Injective (fun o : Owner 2 0 =>
      ((Sum.elim (honestPublicKey ∘ distinctKeys) Fin.elim0) o).val) := by
    rintro (a | a) (b | b) same
    · exact congrArg Sum.inl (distinctExample same)
    · exact Fin.elim0 b
    · exact Fin.elim0 a
    · exact Fin.elim0 a
  obtain ⟨⟨reply,logs⟩, reached⟩ := support_nonempty (fixedPublic sha shake
    (runWallet distinctKeys ((WalletClient 2).query (.inl (.inr (1,message)))) (fun _ => [])))
  obtain ⟨sig, rfl, valid, fresh, used⟩ := bobSigns_aliceFresh distinctKeys sha shake message _ reached
  refine ⟨distinctKeys,⟨_,inj⟩,sig,logs,mem_sampleHonestKeys _,?_,reached,valid,fresh,used⟩
  simp [register,inj]

end DeviceBinding.AnonymousEnrollment

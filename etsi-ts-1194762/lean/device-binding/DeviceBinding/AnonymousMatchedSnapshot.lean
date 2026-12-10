-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousMatchedReadback
import DeviceBinding.AnonymousCollisionPrefix

/-! # The registered reader's snapshot on the retained first pass -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon

private theorem fixedPublic_runReader {A : Type} (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp VerifierReads A) :
    fixedPublic table shake (runReader P) = pure (evalVerifierReads table shake P) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    cases t with
    | inl key =>
      simpa only [fixedPublic, fixedMixedShake, runReader, evalVerifierReads, simulateQ_bind,
        simulateQ_spec_query, Signing.ReplayAuxiliary.resolve, Signing.Table.fixed,
        pure_bind, simulateQ_pure] using ih (table key)
    | inr key =>
      simpa only [fixedPublic, fixedMixedShake, runReader, evalVerifierReads, simulateQ_bind,
        simulateQ_spec_query, Signing.ReplayAuxiliary.resolve, Signing.Table.fixed,
        pure_bind, simulateQ_pure] using ih (shake key)

variable {honest controlled L width limbs : Nat} {G1 Nonce State : Type}
variable [SampleableType Nonce]

/-- Every supported original, including a verifier rejection, retains exactly
the view and message digest read on its own registered first-pass wire. -/
theorem prepareIndexedOriginal_retainedReadAt
    (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs) (profile : Profile)
    (read : Mode1Reader I.PK Nonce G1 L limbs)
    (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (st : IndexedOriginal schema I.K I.PK Nonce State G1 honest controlled)
    (reachable : some st ∈ support (fixedPublic table shake
      (prepareIndexedOriginal I schema profile read chooseControlled pre wallet))) :
    st.original.accepted = retainedReadAt read table shake st.original.profile st.original.issuerKey
      st.original.nonce st.original.presentation := by
  simp only [prepareIndexedOriginal, fixedPublic, fixedMixedShake, simulateQ_bind, mem_support_bind_iff] at reachable
  obtain ⟨keys, _, chosen, _, rest⟩ := reachable
  split at rest
  · simp at rest
  · simp only [simulateQ_bind, mem_support_bind_iff] at rest
    obtain ⟨key, _, ⟨state,issued⟩, _, nonce, _, ⟨pass,logs⟩, _, view, seen, out⟩ := rest
    change view ∈ support (fixedPublic table shake (runReader (read profile (I.pk key) nonce pass.1.1))) at seen
    rw [fixedPublic_runReader, mem_support_pure_iff] at seen
    cases view with
    | none =>
      simp only [pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq] at out
      subst st
      exact (congrArg (Option.map fun v => RetainedAcceptance.mk v (table v.target.message)) seen)
    | some observed =>
      simp only [pure_bind, simulateQ_bind, simulateQ_spec_query, Signing.ReplayAuxiliary.resolve,
        Signing.Table.fixed, simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq] at out
      subst st
      exact (congrArg (Option.map fun v => RetainedAcceptance.mk v (table v.target.message)) seen)

end DeviceBinding.AnonymousEnrollment

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryPhysicalCandidate
import DeviceBinding.ShakeForkOriginalLaw

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private noncomputable def runLogged {A : Type} (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (secret : P256Scalar) (P : OracleComp Client A)
    (st : Signing.PassLog P256Scalar ByteArray) (physical : SigningLog) :=
  (simulateQ (Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret)
    (fixedClient table shake ((simulateQ logPass P).run st))).run physical

private noncomputable def execPhysical {A : Type} (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (secret : P256Scalar) (P : OracleComp Client A) (log : SigningLog) :=
  (simulateQ (Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret)
    (fixedClient table shake P)).run log

private theorem matching_step (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (secret : P256Scalar) (t : Client.Domain) (st : Signing.PassLog P256Scalar ByteArray)
    (r : (Client.Range t × Signing.PassLog P256Scalar ByteArray) × SigningLog)
    (possible : r ∈ support (execPhysical table shake secret ((logPass t).run st) st.2)) : r.1.2.2 = r.2 := by
  rcases t with (n | msg) | ((key | ⟨dst,msg⟩) | key)
  · change r ∈ support (execPhysical table shake secret ((fun coin => (coin,st)) <$> Client.query (.inl (.inl n))) st.2) at possible
    simp only [execPhysical,fixedClient,simulateQ_map,simulateQ_spec_query,StateT.run_map,fixedClientImpl] at possible
    have law := Signing.signingCoins_run p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret n st.2
    rw [law,support_map] at possible
    obtain ⟨z,h,rfl⟩ := possible
    rw [support_map] at h
    obtain ⟨_,_,rfl⟩ := h
    rfl
  · change r ∈ support (execPhysical table shake secret ((fun sig => (sig,Signing.advanceLog st msg sig)) <$>
      Client.query (.inl (.inr msg))) st.2) at possible
    simp only [execPhysical,fixedClient,simulateQ_map,simulateQ_spec_query,StateT.run_map,fixedClientImpl] at possible
    have law := Signing.signingRequest_run p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret msg st.2
    rw [law,support_map] at possible
    obtain ⟨z,h,rfl⟩ := possible
    rw [support_map] at h
    obtain ⟨reply,_,rfl⟩ := h
    cases reply <;> rfl
  all_goals
    change r ∈ support (execPhysical table shake secret ((fun reply => (reply,st)) <$> Client.query _) st.2) at possible
    simp [execPhysical,fixedClient,fixedClientImpl] at possible
    rw [possible]

private theorem matching_logs {A : Type} (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (secret : P256Scalar) (P : OracleComp Client A) (st : Signing.PassLog P256Scalar ByteArray)
    (result : (A × Signing.PassLog P256Scalar ByteArray) × SigningLog)
    (possible : result ∈ support (runLogged table shake secret P st st.2)) : result.1.2.2 = result.2 := by
  induction P using OracleComp.inductionOn generalizing st result with
  | pure a =>
    have eq : result = ((a,st),st.2) := by simpa [runLogged,fixedClient] using possible
    rw [eq]
  | query_bind t next ih =>
    simp only [runLogged,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,fixedClient] at possible
    obtain ⟨z,hs,after⟩ := (mem_support_bind_iff _ _ _).mp possible
    have synced := matching_step table shake secret t st z hs
    rw [← synced] at after
    exact ih z.1.1 z.1.2 result after

/-- Starting with the empty physical signing log, the memoized original pass
records exactly the successful replies recorded by the external signer. This
holds jointly with any private memo returned for replay. -/
theorem original_tape_log_exact {A : Type} (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (secret : P256Scalar) (P : OracleComp Client A)
    (r : ((A × SigningLog) × ReplayMemo) × SigningLog)
    (possible : r ∈ support ((simulateQ (Signing.signingImpl p256XModOrder p256Generator
      (InnerDigestSigning.p256Representative ∘ table) secret)
      (fixedClient table shake (tapePass P (fixedTape.empty,fun _ => none)))).run [])) :
    r.1.1.2 = r.2 := by
  let eval := fun (c : OracleComp Client (A × SigningLog)) =>
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret)
      (fixedClient table shake c)).run []
  have eq := congrArg eval (tapePass_original P)
  simp only [eval,fixedClient,simulateQ_map,StateT.run_map] at eq
  have mapped := Set.mem_image_of_mem (fun z : ((A × SigningLog) × ReplayMemo) × SigningLog => (z.1.1,z.2)) possible
  rw [← support_map] at mapped
  unfold fixedClient at mapped
  rw [eq,support_map] at mapped
  obtain ⟨z,h,match'⟩ := mapped
  have logs := matching_logs table shake secret P (0,[]) z h
  exact (congrArg (fun a : (A × SigningLog) × SigningLog => a.1.2 = a.2) match') ▸ logs

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

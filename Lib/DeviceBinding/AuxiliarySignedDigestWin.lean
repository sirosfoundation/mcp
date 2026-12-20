-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryFixedSigningClient

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem physical_original_digest (table : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128)
    (x : Sample) (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (secret : P256Scalar)
    (log : SigningLog) (r : PhysicalReport Obs Obs) :
    let pass := observePublicPass (profile := profile) pg v parsed wallet
    let signer := Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret
    r ∈ support ((simulateQ signer (physicalPair table (joinedShake outsideShake x.1) pass
      (registeredChoice outsideShake x pass))).run log) →
      r.1.1.1.inner = table (innerMessage pg v r.1.1.1.output) := by
  intro pass signer possible
  have eq : registeredChoice outsideShake x pass =
      fun z => (joinedShake outsideShake (Function.update x.1 z.1.binding x.2),pass) := by
    funext z
    rw [joinedShake_update]
    rfl
  rw [eq,observedPhysicalPair (profile := profile) pg v table outsideShake parsed wallet x] at possible
  rw [simulateQ_map,StateT.run_map,support_map] at possible
  obtain ⟨_,_,rfl⟩ := possible
  rfl

theorem fixed_observed_candidate_le_strong (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (table : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128) (x : Sample) (parsed : ParsedBindingTail pg v)
    (wallet : P256Point → OracleComp Client Out) (secret : P256Scalar) (nonzero : secret ≠ 0)
    (fallback : ByteArray) (s : Nat) (budget : IsQueryBoundP (wallet (secret • p256Generator))
      (fun t => physicalSignCost t = true) s) :
    let Q := secret • p256Generator
    let hash := InnerDigestSigning.p256Representative ∘ table
    let pass := observePublicPass (profile := profile) pg v parsed (wallet Q)
    let pair := physicalPair table (joinedShake outsideShake x.1) pass (registeredChoice outsideShake x pass)
    let signer := Signing.signingImpl p256XModOrder p256Generator hash secret
    let report := physicalCandidate (profile := profile) pg v GT HT valid k schemaWidth nonce Q
    let client := fixedSigningClient (profile := profile) pg v GT HT valid k schemaWidth nonce table outsideShake x parsed wallet
    Pr{let r ← (simulateQ signer pair).run []}[observedOriginalWin secret (report r)] ≤
      Pr{let z ← (simulateQ signer (Signing.lateForgeryReduction client fallback Q)).run []}[
        Signing.StrongWin p256XModOrder p256Generator Q hash z.2 z.1.1 z.1.2] +
        s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  intro Q hash pass pair signer report client
  refine (prEvent_mono_of_support _ _ (fun r => Signing.LateOriginalWin p256XModOrder p256Generator Q hash (report r).1) ?_).trans
    (fixed_physical_candidate_le_strong (profile := profile) pg v GT HT valid k schemaWidth nonce table outsideShake x parsed wallet secret nonzero fallback s budget)
  intro r possible success
  have digest := physical_original_digest (profile := profile) pg v table outsideShake x parsed (wallet Q) secret [] r possible
  obtain ⟨target,sig,ht,hs,hfresh,hpoint,hvalid⟩ := success
  have message : target.message = innerMessage pg v r.1.1.1.output := by
    change (if registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce r.1.1 then
      some (signingTarget v.device r.1.1.1.output) else none) = some target at ht
    split at ht
    · cases ht
      rfl
    · contradiction
  have same : hash target.message = InnerDigestSigning.p256Representative (report r).2 := by
    rw [message]
    exact congrArg InnerDigestSigning.p256Representative digest.symm
  refine ⟨target,sig,ht,hs,hfresh,?_,?_⟩
  · rw [same]
    exact hpoint
  · rw [same]
    exact hvalid

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

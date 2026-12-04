-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledIssuanceRecovery
import DeviceBinding.SelectedRecoveryRelations
import DeviceBinding.AuxiliarySampledSigningBound

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- The public coefficients found by applying both finite scans to the actual retained record. -/
noncomputable def bbsRelationVectorsAt [DecidableEq G1] [DecidableEq Tom] {T U V : Nat}
    (encodeNonce : Nonce → ByteArray) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (k : I.K) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V) : List TomScalar × List BLSScalar :=
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let v := verifier n
  let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce n)
  let table := bbsOutside outside r.1.1
  let views := selectedViews (T := T) (U := U) fits table (scheduledRound profile) score (fun o => o.binding) r.2
  let second := bbsSecond pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1
  selectedOpeningRelations pg v table GT HT valid views (secret • p256Generator)
      (selectedFromSecond pg v views.original second)

omit [SampleableType Nonce] in
/-- On every supported kept record, the sole remaining recovery term is the original-fresh
physical win, a Tom generator relation, or a BLS generator relation. -/
theorem kept_recovery_alternatives [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (k : I.K) (n : Nonce) (P : OracleComp Client Out) (log : SigningLog) (T U V : Nat)
    (r : BbsRecord Out limbs cfg.reps T U V)
    (sampled : r ∈ support (bbsSearch (profile := profile) pg (verifier n) outside secret outsideShake (parsed n) P log T U V))
    (kept : bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside k n r)
    (recover : bbsRecoveryAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside secret k n r)
    (framed : ∀ o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog,
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let Q := secret • p256Generator
    let report := physicalCandidate (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) Q
    let coeffs := bbsRelationVectorsAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside secret k n r
    observedOriginalWin secret (report (r.2.2.1.1 r.2.2.1.2)) ∨
      IsGenRel [GT,HT] coeffs.1 ∨ IsGenRel [pg.Y0,pg.Y1] coeffs.2 := by
  intro Q report coeffs
  let v := verifier n
  let base := bbsOutside outside r.1.1
  let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce n)
  let views := selectedViews (valid.challengeMax.trans (by decide : 128 ≤ 256)) base (scheduledRound profile)
    score (fun o => o.binding) r.2
  let core := selectedFromSecond pg v views.original (bbsSecond pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1)
  have change := kept.1
  simp only [changedGood,firstGood,recordPair,Bool.and_eq_true] at change
  have accepted : score (r.2.2.1.1 r.2.2.1.2).1.1 = true := change.1.1.1
  have reg := (bbsSearch_support (profile := profile) pg v outside secret outsideShake (parsed n) P log T U V r sampled).1
  have family := registered_family_support (profile := profile) pg v base secret outsideShake (parsed n) P log r.2 reg
  have same := (supported_observations (profile := profile) pg v base secret outsideShake r.2.1 (parsed n) P log _
    r.2.2.1.2 family).1
  obtain ⟨salt,msg,holder,shape,hm,hh⟩ := framed _ accepted
  have digest : base (innerMessage pg v views.original.output) = views.original.inner := by
    have read := congrArg InnerDigestNative.Observation.inner same
    change views.original.inner = sha base r.2.2.1.2 (innerMessage pg v views.original.output) at read
    rw [read]
    change innerMessage pg v views.original.output = deviceMessageAddress salt msg holder at shape
    rw [shape,world_device_message indexFits base r.2.2.1.2 salt msg holder hm hh]
  have found := selectedRecovery_candidate_or_relations (profile := profile) pg v base GT HT valid views Q core digest recover
  rcases found with ⟨sig,returned,verified⟩ | breaks
  · exact Or.inl (physicalCandidate_originalWin (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce n)
      secret _ accepted sig returned verified)
  · exact Or.inr breaks
end DeviceBinding.SharedShaReplay.AuxiliaryCommon

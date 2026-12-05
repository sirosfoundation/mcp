-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SelectedEnrolledAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding
open CanonicalFourSlot Socket

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000

theorem lazy_adv_mono_of_fixed_from (P R : OracleComp Raw Bool) (initial : Cache)
    (bound : ∀ table, (∀ key digest, initial key = some digest → table key = digest) → adv (simulateQ (Signing.Table.fixed table) P) ≤ adv (simulateQ (Signing.Table.fixed table) R))
    :
    adv (Prod.fst <$> runPublic P initial) ≤ adv (Prod.fst <$> runPublic R initial) := by
  classical
  obtain ⟨p,hp⟩ := signedRaw_public_execution_from (limbs := 0) (reps := 0) (by decide) P initial
  obtain ⟨r,hr⟩ := signedRaw_public_execution_from (limbs := 0) (reps := 0) (by decide) R initial
  let keys := p ∪ r
  have ep := (hp keys Finset.subset_union_left).prEvent_eq (· = true)
  have er := (hr keys Finset.subset_union_right).prEvent_eq (· = true)
  unfold adv
  rw [← ep, ← er]
  apply prEvent_bind_mono_of_forall_le
  intro x
  exact bound (fun k => (initial k).getD (bbsPublicFunction x k))
    (fun key digest present => by simp [present])

theorem lazy_adv_mono_of_fixed (P R : OracleComp Raw Bool)
    (bound : ∀ table, adv (simulateQ (Signing.Table.fixed table) P) ≤ adv (simulateQ (Signing.Table.fixed table) R))
    (initial : Cache := fun _ => none) :
    adv (Prod.fst <$> runPublic P initial) ≤ adv (Prod.fst <$> runPublic R initial) :=
  lazy_adv_mono_of_fixed_from P R initial (fun table _ => bound table)

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

omit [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem original_score_mono (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (pv : ParsedBindingTail pg v) (wallet : OracleComp Client Out)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (log : SigningLog)
    (a b : Obs × SigningLog → Bool) (table : ByteArray → BindingDigest)
    (incl : ∀ sh o l, a (fixedObservation (profile := profile) pg v table sh pv o,l) = true →
      b (fixedObservation (profile := profile) pg v table sh pv o,l) = true) :
    adv (simulateQ (Signing.Table.fixed table) (originalRawScore (profile := profile) pg v secret
      outsideShake pv wallet log a)) ≤ adv (simulateQ (Signing.Table.fixed table)
      (originalRawScore (profile := profile) pg v secret outsideShake pv wallet log b)) := by
  simp only [adv,originalRawScore,simulateQ_bind,Signing.simulateQ_fixed_liftCoins,compileFixed,simulateQ_pure]
  apply prEvent_bind_mono_of_forall_le
  intro x
  let sh := joinedShake outsideShake x.1
  let f := fixedObservation (profile := profile) pg v table sh pv
  have law := fixedOriginalMap table sh wallet (observePublicPass (profile := profile) pg v pv wallet)
    f (observedPass_fixed (profile := profile) pg v table sh pv wallet)
  simp only [sh] at law
  rw [law]
  simp only [simulateQ_map,StateT.run_map,bind_map_left,attachLog]
  apply prEvent_bind_mono_of_forall_le
  intro z
  by_cases h : a (f z.1.1,z.1.2) = true
  · have hb : b (f z.1.1,z.1.2) = true := incl sh z.1.1 z.1.2 h
    simp [h,hb]
  · have ha : a (f z.1.1,z.1.2) = false := Bool.eq_false_iff.mpr h
    simp [ha]

variable [SampleableType Nonce]
omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- A source verifier need only imply the selected event on one authentic observation.
The same key, nonce, original presentation, SHA replies and physical signing log feed both
scores. Rejected outputs and any additional source vetoes are allowed. -/
theorem enrolledScore_adv_mono (v : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (pv : ∀ n, ParsedBindingTail pg (v n)) (a b : I.K → Nonce → Obs × SigningLog → Bool)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat) (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (incl : ∀ k n table sh o l, a k n (fixedObservation (profile := profile) pg (v n) table sh (pv n) o,l) = true →
      b k n (fixedObservation (profile := profile) pg (v n) table sh (pv n) o,l) = true) :
    let run := fun score => enrolledScoreProgram (profile := profile) pg v pv score secret outsideShake
      signedIndex issuedLimbs pre wallet log
    adv (Prod.fst <$> runPublic (run a) (fun _ => none)) ≤ adv (Prod.fst <$> runPublic (run b) (fun _ => none)) := by
  intro run
  apply lazy_adv_mono_of_fixed
  intro table
  simp only [adv,run,enrolledScoreProgram,simulateQ_bind,Signing.simulateQ_fixed_liftCoins]
  apply prEvent_bind_mono_of_forall_le
  intro k
  apply prEvent_bind_mono_of_forall_le
  intro z
  exact original_score_mono (profile := profile) pg (v z.2) (pv z.2) _ secret outsideShake log _ _ table
    (incl k z.2 table)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

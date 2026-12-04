-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryScoredPair

/-! The SHAKE-centred physical pair that underlies registered acceptance
and the family used for the finite search have the same observed law
after sampling the original and replacement SHAKE words. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private theorem signing_coins {A : Type} (pc : ProbComp A) (log : SigningLog)
    (hash : ByteArray → P256Scalar) (secret : P256Scalar) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator hash secret)
      (liftComp pc Physical)).run log = (fun a => (a,log)) <$> pc := by
  let impl : QueryImpl (ByteArray →ₒ Option (Signing.Signature P256Scalar)) (StateT SigningLog ProbComp) :=
    fun m => Signing.signingImpl p256XModOrder p256Generator hash secret (.inr m)
  have he : Signing.signingImpl p256XModOrder p256Generator hash secret = coins (S := SigningLog) + impl := by
    funext t
    cases t <;> rfl
  rw [he]
  change (simulateQ (coins (S := SigningLog) + impl)
    (liftComp pc (unifSpec + (ByteArray →ₒ Option (Signing.Signature P256Scalar))))).run log = _
  rw [QueryImpl.simulateQ_add_liftComp_left, Star.coins_run_any]

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

def registeredChoice (outsideShake : ByteArray → Prefix128) (x : Sample) (pass : OracleComp Client Obs)
    (original : Obs × SigningLog) : (ByteArray → Prefix128) × OracleComp Client Obs :=
  (Function.update (joinedShake outsideShake x.1) (ShakeProjection.address original.1.binding) x.2,pass)

noncomputable def registeredSearch (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v) (P : OracleComp Client Out)
    (log : SigningLog) (T U : Nat) := do
  let x ← $ᵗ Sample
  let pass := observePublicPass (profile := profile) pg v parsed P
  let z ← searchExperiment (enriched limbs cfg.reps outside secret (joinedShake outsideShake x.1)
    pass (registeredChoice outsideShake x pass) log) T U
  pure (x,z)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- This is the actual registered two-pass observer, with its score and
root chosen from the wallet output. A common original public SHA table
is retained on both sides. The full physical signing log is still in the
enriched report and can be used when accounting for late signatures. -/
theorem registeredSearch_observed (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v) (P : OracleComp Client Out)
    (log : SigningLog) (T U : Nat) :
    (fun z => let w := z.2.1.2
              let r := z.2.1.1 w
              (w,z.1,r.1)) <$> registeredSearch (profile := profile) pg v outside secret outsideShake parsed P log T U =ᵈ
      (do let w ← $ᵗ World limbs cfg.reps
          let r ← observedExperiment (profile := profile) pg v secret (sha outside w) outsideShake P parsed log
          pure (w,r)) := by
  let pass := observePublicPass (profile := profile) pg v parsed P
  let pair := fun (x : Sample) (w : World limbs cfg.reps) =>
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ sha outside w) secret)
      (physicalPair (sha outside w) (joinedShake outsideShake x.1) pass (registeredChoice outsideShake x pass))).run log
  let observe := fun (x : Sample) (w : World limbs cfg.reps) => (fun r : PhysicalReport Obs Obs => (w,x,r.1)) <$> pair x w
  trans (do let x ← $ᵗ Sample; let w ← $ᵗ World limbs cfg.reps; observe x w)
  · unfold registeredSearch
    rw [map_bind]
    apply _root_.EvalDistEq.bind_right
    intro x
    have law := (trial_physical_law limbs cfg.reps outside secret (joinedShake outsideShake x.1)
      pass (registeredChoice outsideShake x pass) log T U).map (fun r => (r.1,x,r.2.1))
    simpa only [publicPairReport,observe,pair,pass,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] using law
  · refine (OracleComp.EvalDistEq.bind_bind_swap _ _ observe).trans ?_
    apply _root_.EvalDistEq.bind_right
    intro w
    simp only [observedExperiment,simulateQ_bind,StateT.run'_eq,StateT.run_bind,signing_coins,
      simulateQ_pure,StateT.run_pure,observe,pair,pass,
      map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
    rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

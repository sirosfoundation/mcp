-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PublicEnrollmentQuadratic
import DeviceBinding.SignedRawPublicExecution

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding
open CanonicalFourSlot Socket

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- Only the original wallet, signer and observing verifier run. There is no replay in this client. -/
noncomputable def originalRawScore (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out) (log : SigningLog)
    (score : Obs × SigningLog → Bool) : OracleComp Raw Bool := do
  let x ← liftComp ($ᵗ Sample) Raw
  let pass := observePublicPass (profile := profile) pg v parsed wallet
  let result ← lowerRaw (compileMarked secret (joinedShake outsideShake x.1) (originalClient pass) log)
  pure (score result.1)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- For every SHA function the acceptance bit is the score of the genuine first pass, even when
the replay signs further messages. This equality is at the original wallet output and logical log. -/
theorem originalRawScore_fixed (table : ByteArray → BindingDigest) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v) (wallet : OracleComp Client Out)
    (log : SigningLog) (score : Obs × SigningLog → Bool) :
    simulateQ (Signing.Table.fixed table) (originalRawScore (profile := profile) pg v secret outsideShake parsed wallet log score)
      =ᵈ (firstGood (fun _ => score)) <$> observedExperiment (profile := profile) pg v secret table outsideShake wallet parsed log := by
  let pass := observePublicPass (profile := profile) pg v parsed wallet
  let handler := Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret
  have one (x : Sample) := (physical_pair_original table secret (joinedShake outsideShake x.1) pass
    (fun o => (Function.update (joinedShake outsideShake x.1) (ShakeProjection.address o.1.binding) x.2, pass)) log).map score
  simp only [originalRawScore,simulateQ_bind,Signing.simulateQ_fixed_liftCoins,compileFixed,simulateQ_pure,
    observedExperiment,StateT.run'_eq,StateT.run_bind,signing_coins,StateT.run_pure,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  apply _root_.EvalDistEq.bind_right
  intro x
  simpa only [firstGood,pass,handler,map_eq_bind_pure_comp,StateT.run'_eq,Function.comp_def,bind_assoc,pure_bind] using one x

variable [SampleableType Nonce]
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- Actual pre-nonce issuance, uniform request nonce, wallet and randomized device, followed
by the original verifier. Direct SHA calls, XMD and the device signer's message digest all query Raw. -/
noncomputable def enrolledRawScore
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) : OracleComp Raw Bool := do
  let Q := secret • p256Generator
  let k ← liftComp I.keyGen Raw
  let z ← liftComp (preNonceDraw I k Q signedIndex issuedLimbs pre (Nonce := Nonce)) Raw
  let v := verifier z.2
  originalRawScore (profile := profile) pg v secret outsideShake (parsed z.2) (wallet z.1.1 z.2 Q) log
    (registeredScore (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce z.2))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

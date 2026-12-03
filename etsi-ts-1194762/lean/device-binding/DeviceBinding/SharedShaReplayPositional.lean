-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayFusion
import DeviceBinding.InnerDigestNativeReplay

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd Socket Star CanonicalFourSlot
open Signing.ReplayAuxiliary

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1) (GT HT : Tom)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

local notation "Challenge" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Presentation" => Out × (Fin 4 → Challenge)
local notation "Logged" => Presentation × SigningLog
local notation "PositionKey(" q ")" => Fin (q + 4) → Challenge
local notation "PositionOutput(" q ")" => RunOut 4 q Logged

abbrev RegisteredPositionalProver (profile : Profile) (limbs : Nat) (cfg : TransferConfig) (Out : Type) :=
  P256Point → OracleComp (Signing.WithSigner Key (MixedChallenge profile limbs cfg.reps cfg.bc) P256Scalar ByteArray + ReplayAux)
    (Out × (Fin 4 → MixedChallenge profile limbs cfg.reps cfg.bc))

private def digestHash (digest : BindingDigest) : ByteArray → P256Scalar :=
  fun _ => InnerDigestSigning.p256Representative digest

private noncomputable def deviceScene (digest : BindingDigest) :=
  setting (profile := profile) v.codec v.scalar v.device p256_order_annihilates (digestHash digest) pg GT HT v.ok

private def positionalEligible (k : I.K) (schemaWidth : Nat) (nonce : ByteArray) (out : Logged) : Prop :=
  (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement out.1.1)).nonce = nonce ∧
    DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
    Signing.MessageFresh out.2 (innerMessage pg v out.1.1) ∧ v.core.pk ((v.scalar 0).statement out.1.1) = I.pk k

private noncomputable def positionalScene (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (digest : BindingDigest) :=
  restrictS (Signing.loggedSetting (deviceScene (profile := profile) pg GT HT v digest))
    (positionalEligible (profile := profile) pg v k schemaWidth nonce)

private def scheduleDigest (q : Nat) (msg : ByteArray) :
    OracleComp (OpenSchedule PositionKey(q) PositionOutput(q) ReplayAux) BindingDigest :=
  (OpenSchedule PositionKey(q) PositionOutput(q) ReplayAux).query (.inr (.inl (.inl msg)))

private noncomputable def positionalRest (k : I.K) (schemaWidth : Nat) (nonce : ByteArray) (q : Nat) :=
  firstAcceptingOpen (positionalScene (profile := profile) pg GT HT v k schemaWidth nonce 0)
    (fourSlot profile limbs cfg.reps cfg.bc) q
    (fun centre original => do
      let digest ← scheduleDigest (profile := profile) (limbs := limbs) (cfg := cfg) (Out := Out) q
        (innerMessage pg v original.out.1.1)
      pure (accRun (positionalScene (profile := profile) pg GT HT v k schemaWidth nonce digest) centre original))
    (fun i replay challenge => do
      let digest ← scheduleDigest (profile := profile) (limbs := limbs) (cfg := cfg) (Out := Out) q
        (innerMessage pg v replay.out.1.1)
      pure (verRun (positionalScene (profile := profile) pg GT HT v k schemaWidth nonce digest) i replay challenge))

private noncomputable def positionalRecover (result : Option (Logged × ReplayProofAt v.codec v.scalar profile)) :
    OracleComp Client (Option (Signing.Signature P256Scalar)) := do
  match result with
  | none => pure none
  | some (original, proofs) =>
    let digest ← sha (innerMessage pg v original.1.1)
    pure (authenticationRecover (profile := profile) v.device v.scalar (digestHash digest) pg GT HT v.ok v.core v.plugins
      original.1 proofs)

open Classical in
/-- Run the genuine four-slot first-accepting schedule. Each callback reuses
the physical private-coin tape and indexed signing memo, while the registered
checks read the exact byte-message digest through the public port. The
positioned prover supplies the typed challenge interface. -/
noncomputable def registeredPositionalClient (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (P : RegisteredPositionalProver profile limbs cfg Out) (q fuel : Nat) : ReplayClient :=
  let pass := fun Q centre memo =>
    signedStarPass (deviceScene (profile := profile) pg GT HT v 0) (P Q) q centre memo
  { State := OpenState ReplayMemo PositionKey(q) PositionOutput(q)
      (Option (Logged × ReplayProofAt v.codec v.scalar profile)) ReplayAux
    original := fun Q =>
      openOriginal (fun Q => embed (Signing.initSigningTape Q))
        (embed (liftComp ($ᵗ PositionKey(q)) Physical)) pass
        (fun _ original => if positionalEligible (profile := profile) pg v k schemaWidth nonce original.out
          then authenticationTarget (profile := profile) v.device original.out.1 else none)
        (positionalRest (profile := profile) pg GT HT v k schemaWidth nonce q) Q
    replays := fun Q => openCapped (pass Q) (positionalRecover (profile := profile) pg GT HT v) fuel }

private def promotePositionalDigest {C : Type} :
    QueryImpl (Signing.WithSigner Key C P256Scalar ByteArray + InnerDigestNative.DigestPort)
      (OracleComp (Signing.WithSigner Key C P256Scalar ByteArray + ReplayAux))
  | .inl base => (Signing.WithSigner Key C P256Scalar ByteArray + ReplayAux).query (.inl base)
  | .inr msg => (Signing.WithSigner Key C P256Scalar ByteArray + ReplayAux).query (.inr (.inl (.inl msg)))

/-- Route the existing native positional callback's open message digest
queries into the common byte port used by the physical signer. -/
noncomputable def nativeRegisteredPositions (valid : cfg.Valid)
    (P : SharedDeviceProver limbs cfg.reps Out) : RegisteredPositionalProver profile limbs cfg Out :=
  fun Q => simulateQ promotePositionalDigest
    (InnerDigestNative.decorateOpen (keys v.codec v.scalar v.device)
      (InnerDigestNative.restoreOpen (profile := profile) valid (P Q)))

/-- At the original callback, compare the actual registered observer with
the positional acceptance event. Each selected hash input must occur at an
identified position with the specified answer. This premise includes a
position reached earlier by an arbitrary public raw query. -/
theorem registeredPositional_accepts (k : I.K) (schemaWidth : Nat) (nonce : ByteArray) (valid : cfg.Valid)
    (obs : InnerDigestNative.Observation Out limbs cfg.reps) (log : SigningLog) (q : Nat)
    (centre : PositionKey(q)) (run : PositionOutput(q)) (answers : Fin 4 → Challenge)
    (hOutput : run.out = ((obs.output, answers), log))
    (hPositions : ∀ i, ∃ j, run.idx i = some j ∧ centre j = answers i)
    (hScalar : ∀ i : Fin 3, bbsScalarView (answers i.castSucc).1 = obs.scalars i)
    (hDevice : (answers (Fin.last 3)).2 = projectDeviceTuple profile limbs cfg.reps cfg.bc
      (valid.challengeMax.trans (by decide)) (obs.binding, obs.words)) :
    accRun (positionalScene (profile := profile) pg GT HT v k schemaWidth nonce obs.inner) centre run =
      registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (obs, log) := by
  classical
  let scene := positionalScene (profile := profile) pg GT HT v k schemaWidth nonce obs.inner
  have hAcc : accRun scene centre run = scene.accepts run.out answers := by
    simp only [accRun, StarSetting.accepts]
    congr 1
    apply congrArg (List.all (List.finRange 4))
    funext i
    obtain ⟨j, hIndex, hAnswer⟩ := hPositions i
    simp [hIndex, hAnswer, goodAt]
  rw [hAcc, hOutput]
  exact (registeredScore_eq_setting (profile := profile) pg v GT HT valid k schemaWidth nonce obs log
    answers hScalar hDevice).symm

/-- A replay child is checked at the same selected position as its original.
When its observed native reply matches the answer installed at that position,
the scheduler's child check equals the native verifier's slot check. -/
theorem registeredPositional_child_accepts (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (obs : InnerDigestNative.Observation Out limbs cfg.reps) (log : SigningLog) (q : Nat)
    (run : PositionOutput(q)) (answers : Fin 4 → Challenge) (slot : Fin 4) (position : Fin (q + 4))
    (challenge : Challenge) (nativeReply : Nat ⊕ DeviceAnswer profile limbs cfg.reps cfg.bc)
    (hOutput : run.out = ((obs.output, answers), log)) (hPosition : run.idx slot = some position)
    (hAnswer : answers slot = challenge)
    (hReply : mixedReply (keys v.codec v.scalar v.device slot obs.output) challenge = nativeReply) :
    (decide (run.idx slot = some position) &&
      verRun (positionalScene (profile := profile) pg GT HT v k schemaWidth nonce obs.inner) slot run challenge) =
      nativeCheckAt (profile := profile) v.codec v.scalar v.device p256_order_annihilates
        (digestHash obs.inner) pg GT HT slot obs.output nativeReply := by
  classical
  have positionOK : decide (run.idx slot = some position) = true := decide_eq_true hPosition
  rw [positionOK, Bool.true_and, verRun, hOutput, ← hReply, ← hAnswer]
  exact setting_accepts_at (profile := profile) v.codec v.scalar v.device p256_order_annihilates
    (digestHash obs.inner) pg GT HT v.ok slot obs.output answers

/-- The selected canonical hash key agrees in the original and the
one-coordinate child of the settled positional world, whenever both runs
actually retain that position for the given slot. The world freezes both
auxiliary replies and the exact addressed byte-signing replies. -/
theorem registeredPositional_sameReplayKey (P : RegisteredPositionalProver profile limbs cfg Out)
    (Q : P256Point) (aux : (t : ReplayAux.Domain) → ReplayAux.Range t)
    (signatures : Nat × ByteArray → Option (Signing.Signature P256Scalar))
    (q : Nat) (F : PositionKey(q) → PositionOutput(q))
    (hWorld : F ∈ support (Rewinding.fixedTape.eagerTable
      (posRun (Signing.loggedSetting (deviceScene (profile := profile) pg GT HT v 0))
        (Signing.fixedSignerProver signatures (simulateQ (resolve aux) (P Q))) q)))
    (centre : PositionKey(q)) (slot : Fin 4) (position : Fin (q + 4)) (replacement : Challenge)
    (original : (F centre).idx slot = some position)
    (child : (F (Function.update centre position replacement)).idx slot = some position) :
    keys v.codec v.scalar v.device slot (F centre).out.1.1 =
      keys v.codec v.scalar v.device slot (F (Function.update centre position replacement)).out.1.1 := by
  have hPrefix : ∀ i, i < position → centre i = (Function.update centre position replacement) i := by
    intro i hi
    rw [Function.update_of_ne (ne_of_lt hi)]
  have same := eagerTable_hashOf_eq _ _ q hWorld hPrefix original child
  simpa only [Signing.loggedSetting_hashOf, deviceScene, setting_hashOf] using same

/-- On this genuine positional client, agreement on actual reachable signing
snapshots transports the complete physical target trial, including the full
chronological log, to the virtual SHA signer score. -/
theorem registeredPositionalStrong_agrees (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (P : RegisteredPositionalProver profile limbs cfg Out) (q fuel : Nat)
    (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (fallback : ByteArray) (table : Cache) (secret : P256Scalar)
    (h : let client := registeredPositionalClient (profile := profile) pg GT HT v k schemaWidth nonce P q fuel
      ReachableSignerAgreement readAuthenticationB0 targets physicalSha secret (AlignedCandidateDigest targets physicalSha)
        (externalLateAdversary shake client fallback (secret • p256Generator)) table []) :
    let client := registeredPositionalClient (profile := profile) pg GT HT v k schemaWidth nonce P q fuel
    Signing.strongForgeTrial p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ physicalSha)
      (fixedTargetSigningAdversary targets shake client fallback table) secret =ᵈ
      (virtualTargetRun readAuthenticationB0 targets secret
        (externalLateAdversary shake client fallback (secret • p256Generator)) table [] >>= virtualTargetScore targets secret) := by
  dsimp only
  rw [← targetStrongTrial_eq]
  exact targetStrongTrial_agrees _ _ _ _ _ _ _ h

/-- The named immutable ECDSA trial agrees with the closed programmed score
for this actual four-slot callback under reachable signer and target-digest
agreement. Position selection and per-slot raw reply correspondence are the
separate base and replay-child lemmas. -/
theorem registeredPositionalStrong_closed (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (P : RegisteredPositionalProver profile limbs cfg Out) (q fuel : Nat)
    (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (fallback : ByteArray) (table : Cache) (secret : P256Scalar)
    (h : let client := registeredPositionalClient (profile := profile) pg GT HT v k schemaWidth nonce P q fuel
      ReachableSignerAgreement readAuthenticationB0 targets physicalSha secret (AlignedCandidateDigest targets physicalSha)
        (externalLateAdversary shake client fallback (secret • p256Generator)) table []) :
    let client := registeredPositionalClient (profile := profile) pg GT HT v k schemaWidth nonce P q fuel
    Signing.strongForgeTrial p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ physicalSha)
      (fixedTargetSigningAdversary targets shake client fallback table) secret =ᵈ
      (fun z => z.1.getD false) <$> simulateQ (Signing.Table.fixed targets)
        (targetClient readAuthenticationB0 (strongProgram secret shake client fallback) table) := by
  dsimp only
  rw [← targetStrongTrial_eq]
  exact targetStrongTrial_closed _ _ _ _ _ _ _ h

end DeviceBinding.SharedShaReplay

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayCallbacks
import DeviceBinding.InnerDigestRegistered

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd Socket Star CanonicalFourSlot

set_option exponentiation.threshold 1024

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Read the device words in the verifier's order: transfers, SHAKE bits,
separate PA if selected, on-curve, then link. The existing typed projection
discards the zero placeholders for the shared-bit profile's unused PA words. -/
def verifierWords (profile : Profile) (limbs reps : Nat) (digest : BindingDigest) :
    OracleComp Client (RawDeviceDerivations limbs reps) := do
  let derive := fun addr => derivation (derivationAddress digest addr)
  let transfer ← seqFin (fun j : Fin limbs => seqFin (fun t : Fin reps => derive (.inl (j, t))))
  let bits ← derive (.inr (.inr (.inr (.inl ()))))
  let pa ← match profile with
    | .sharedBit => pure (fun _ : SMRound => 0)
    | .separatePA => seqFin (fun i : SMRound => derive (.inr (.inr (.inr (.inr i)))))
  let onCurve ← derive (.inr (.inl ()))
  let link ← derive (.inr (.inr (.inl ())))
  pure fun
    | .inl (j, t) => transfer j t
    | .inr (.inl ()) => onCurve
    | .inr (.inr (.inl ())) => link
    | .inr (.inr (.inr (.inl ()))) => bits
    | .inr (.inr (.inr (.inr i))) => pa i

variable {G1 Tom Out Pre Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

private def scalarPayload (i : Fin 3) (out : Out) : ByteArray :=
  let port := v.scalar i
  let statement := port.statement out
  port.payload statement (port.fs.firstMsg statement (port.proof out))

def registeredScalarAddress (i : Fin 3) (out : Out) : InnerDigestNative.ScalarKey :=
  (mixedScalarDST i, scalarPayload pg v i out)

/-- Run the registered callback against bytes. The message and retained tail
come from the original output being scored, and the binding address uses the
exact digest word returned by the direct message lookup. -/
noncomputable def observe (parsed : ParsedBindingTail pg v) (out : Out) :
    OracleComp Client (InnerDigestNative.Observation Out limbs cfg.reps) := do
  let scalars ← seqFin (fun i : Fin 3 => scalar (registeredScalarAddress pg v i out))
  let inner ← sha (innerMessage pg v out)
  let binding ← sha (bindingAddress inner (BindingTail.toBytes limbs cfg.reps (parsed.tail out)))
  let words ← verifierWords profile limbs cfg.reps binding
  pure ⟨out, scalars, inner, binding, words⟩

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem observed_binding_address (parsed : ParsedBindingTail pg v) (digest : BindingDigest) (out : Out) :
    bindingAddress digest (BindingTail.toBytes limbs cfg.reps (parsed.tail out)) =
      bindingAddress digest (v.device.first out).val := by
  rw [parsed.sameBytes]

/-- The prover and verifier run in a single client, so an observer may read a
SHA address already reached by the prover or its physical signer. -/
noncomputable def registeredPass (parsed : ParsedBindingTail pg v)
    (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) :
    OracleComp Client (InnerDigestNative.Observation Out limbs cfg.reps) := do
  let out ← source P
  observe (profile := profile) pg v parsed out

/-- The earlier registered score depends on the real observer and signing
log. Its independent auxiliary caches and attempt count are irrelevant here. -/
noncomputable def registeredScore (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray)
    (trace : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog) : Bool :=
  innerScore (profile := profile) pg GT HT v valid k schemaWidth nonce
    ((trace.1, (fun _ => none, fun _ => none)), (0, trace.2))

private def scalarWord (value : Nat) : FieldWord :=
  ⟨value % bbsScalarOrder, (Nat.mod_lt _ (by decide : 0 < bbsScalarOrder)).trans_le (by decide)⟩

private def observedAnswers (valid : cfg.Valid) (obs : InnerDigestNative.Observation Out limbs cfg.reps) :
    Fin 4 → MixedChallenge profile limbs cfg.reps cfg.bc :=
  let project := Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc (valid.challengeMax.trans (by decide))
  let device := (project (obs.binding, obs.words)).1
  Fin.lastCases (0, device) (fun i => (scalarWord (obs.scalars i), device))

theorem observedAnswers_scalar (valid : cfg.Valid) (obs : InnerDigestNative.Observation Out limbs cfg.reps)
    (i : Fin 3) (hn : obs.scalars i < bbsScalarOrder) :
    bbsScalarView ((observedAnswers (profile := profile) valid obs i.castSucc).1) = obs.scalars i := by
  simp [observedAnswers, scalarWord, bbsScalarView, Nat.mod_eq_of_lt hn]

/-- Install the actual registered public observer in every original or replay
pass of the capped scheduler. The original score uses the original pass's
physical responses. The scheduler supplies which passes to try and checked
second proofs; recovery is always run at the original message and observer. -/
noncomputable def registeredCapped {Key : Type} (GT HT : Tom) (valid : cfg.Valid)
    (parsed : ParsedBindingTail pg v) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (centre : OracleComp Client Key)
    (P : Key → P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out)
    (rest : Key → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog →
      OracleComp (Signing.ReplayAuxiliary.OpenSchedule Key
        (InnerDigestNative.Observation Out limbs cfg.reps × SigningLog) ReplayAux)
        (Option (ReplayProofAt v.codec v.scalar profile)))
    (fuel : Nat) : ReplayClient :=
  cappedClient centre
    (fun Q key => registeredPass (profile := profile) pg v parsed (P key Q))
    (fun _ trace => if registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce trace
      then authenticationTarget (profile := profile) v.device (trace.1.output, observedAnswers valid trace.1)
      else none)
    (fun key trace => (fun proofs => (trace.1, proofs)) <$> rest key trace)
    (fun (obs, proofs) => match proofs with
      | none => pure none
      | some second => do
        let digest ← sha (innerMessage pg v obs.output)
        pure (authenticationRecover (profile := profile) v.device v.scalar
          (fun _ => InnerDigestSigning.p256Representative digest) pg GT HT v.ok v.core v.plugins
          (obs.output, observedAnswers valid obs) second)) fuel

/-- The original registered pass uses a fresh signing key, the actual
registered pre-issuance handler, and the nonce sampled after issuance. The
returned issuance log is the log produced by that handler. -/
noncomputable def registeredOriginal [SampleableType Nonce]
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n))
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) Pre)
    (P : Pre → Nonce → SharedDeviceProver limbs cfg.reps Out)
    (shake : ByteArray → Prefix128) :
    OracleComp Raw (Nonce × List (Fin L → BLSScalar) ×
       (InnerDigestNative.Observation Out limbs cfg.reps × SigningLog)) := do
  let secret ← liftComp (Signing.sampleSigningKey P256Scalar) Raw
  let publicKey := secret.val • p256Generator
  let ((state, issued), nonce) ← liftComp
    (preNonceDraw I k publicKey signedIndex (signingKeyEnrollment cfg.bx width secret).issuedLimbs pre) Raw
  let trace ← lowerRaw (compileMarked secret.val shake
    (registeredPass (profile := profile) pg (verifier nonce) (parsed nonce) (P state nonce publicKey)) [])
  pure (nonce, issued, trace)

end DeviceBinding.SharedShaReplay

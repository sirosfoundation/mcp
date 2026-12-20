-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestNative
import DeviceBinding.DerivedAuthentication
import DeviceBinding.ReplayAuxiliary

/-! # The common digest port in the native callback

The reverse ownership map and blind cache stay local to a pass. Every digest
read, including the read that establishes ownership when signing, goes to one
retained port outside all native translation and replay handlers.
-/

namespace DeviceBinding.InnerDigestNative

open OracleComp OracleSpec Socket
open Signing.ReplayAuxiliary

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

abbrev DigestPort := ByteArray →ₒ BindingDigest

variable {limbs reps : Nat} {Out : Type}

/-- Read the shared digest for explicit requests and signatures. Besides those
reads, use the same local stepping function as the fixed-table experiment. -/
noncomputable def forwardOpenImpl :
    QueryImpl (Source limbs reps)
      (StateT (State limbs reps) (OracleComp (Target limbs reps + DigestPort)))
  | .inl (.inl (.inl (.inr msg))) => fun st => do
      let digest ← (Target limbs reps + DigestPort).query (.inr msg)
      pure (digest, Function.update st.1 digest (some msg), st.2)
  | .inl (.inr msg) => fun st => do
      let digest ← (Target limbs reps + DigestPort).query (.inr msg)
      embed ((forwardImpl (fun _ => digest) (.inl (.inr msg))).run st)
  | t => fun st => embed ((forwardImpl (fun _ => 0) t).run st)

/-- Fixing the extra replies recovers the callback's full reverse map, blind
cache and output. -/
theorem forwardOpenImpl_fixed (digests : ByteArray → BindingDigest) (t : (Source limbs reps).Domain)
    (st : State limbs reps) :
    simulateQ (resolve (Aux := DigestPort) digests) ((forwardOpenImpl t).run st) =
      (forwardImpl digests t).run st := by
  rcases t with (((n | msg) | ⟨digest, tail⟩) | msg) | (scalar | derivation)
  · exact resolve_embed digests _
  · change simulateQ (resolve (Aux := DigestPort) digests)
      ((liftM ((Target limbs reps + DigestPort).query (.inr msg)) :
        OracleComp (Target limbs reps + DigestPort) BindingDigest) >>= fun digest =>
        pure (digest, Function.update st.1 digest (some msg), st.2)) =
      pure (digests msg, Function.update st.1 (digests msg) (some msg), st.2)
    simp only [simulateQ_bind, simulateQ_spec_query, resolve, pure_bind, simulateQ_pure]
  · exact resolve_embed digests _
  · change simulateQ (resolve (Aux := DigestPort) digests)
      ((liftM ((Target limbs reps + DigestPort).query (.inr msg)) :
        OracleComp (Target limbs reps + DigestPort) BindingDigest) >>= fun digest =>
        embed ((forwardImpl (fun _ => digest) (.inl (.inr msg))).run st)) = _
    simp only [simulateQ_bind, simulateQ_spec_query, resolve, pure_bind, resolve_embed]
    rfl
  · exact resolve_embed digests _
  · exact resolve_embed digests _

/-- Keep the digest port alongside the ideal root, derivation and physical
signing ports of the native prover translation. -/
noncomputable def forwardOpen (P : OracleComp (Source limbs reps) Out) :
    OracleComp (Target limbs reps + DigestPort) Out :=
  Prod.fst <$> (simulateQ forwardOpenImpl P).run (fun _ => none, fun _ => none)

theorem forwardOpen_fixed (digests : ByteArray → BindingDigest) (P : OracleComp (Source limbs reps) Out) :
    simulateQ (resolve (Aux := DigestPort) digests) (forwardOpen P) = forward digests P := by
  unfold forwardOpen forward
  rw [simulateQ_map]
  congr 1
  generalize ((fun _ => none, fun _ => none) : State limbs reps) = st
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    rw [forwardOpenImpl_fixed]
    exact bind_congr fun z => ih z.1 z.2

/-- Compile a raw device prover to the typed native prover, forwarding all
public message-digest requests past the derived tuple and padding caches. -/
noncomputable def restoreOpen {profile : Profile} {cfg : TransferConfig} (valid : cfg.Valid)
    (P : OracleComp (Source limbs cfg.reps) Out) :
    OracleComp (Signing.NativeMixedWithSigner ScalarKey LogicalDeviceKey
      (DeviceAnswer profile limbs cfg.reps cfg.bc) P256Scalar ByteArray + DigestPort) Out := by
  let h : cfg.bc ≤ 384 := valid.challengeMax.trans (by decide)
  letI := Signing.sampleableDiscardedDeviceBits profile limbs cfg.reps cfg.bc h
  let withTuple := Prod.fst <$> (simulateQ (relay DerivedAuxiliary.forwardImpl) (forwardOpen P)).run
    DerivedAuxiliary.emptyTranslation
  exact Prod.fst <$> (simulateQ (relay (Signing.restoreRawTupleImpl
    (Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc h))) withTuple).run (fun _ => none)

theorem restoreOpen_fixed {profile : Profile} {cfg : TransferConfig} (valid : cfg.Valid)
    (digests : ByteArray → BindingDigest) (P : P256Point → OracleComp (Source limbs cfg.reps) Out) (Q : P256Point) :
    simulateQ (resolve (Aux := DigestPort) digests) (restoreOpen (profile := profile) valid (P Q)) =
      CanonicalFourSlot.restoreSeparateDeviceProver (profile := profile) valid (fun Q => forward digests (P Q)) Q := by
  unfold restoreOpen CanonicalFourSlot.restoreSeparateDeviceProver Signing.restoreRawTuple DerivedAuxiliary.forward
  simp only [StateT.run'_eq]
  simp only [StateT.run_map, simulateQ_map, relay_fixed, forwardOpen_fixed]

/-- Native proof decoration retains digest queries alongside physical signing.
The ordinary public verifier lookups still run in their original order. -/
def decorateOpen {Device : Type} {n : Nat}
    (keys : Fin n → Out → ScalarKey ⊕ LogicalDeviceKey)
    (P : OracleComp (Signing.NativeMixedWithSigner ScalarKey LogicalDeviceKey Device
      P256Scalar ByteArray + DigestPort) Out) :
    OracleComp (Signing.PaddedMixedWithSigner ScalarKey LogicalDeviceKey Device P256Scalar ByteArray + DigestPort)
      (Out × (Fin n → FieldWord × Device)) := do
  let o ← simulateQ (relayPure Signing.translateSignedMixedImpl) P
  let replies ← embed (Signing.paddedOpen (collectMixed fun i => keys i o))
  pure (o, replies)

/-- With one fixed table, the decorated prover matches the exact callback
consumed by the existing positional, tape and signing code. -/
theorem decorateOpen_fixed {Device : Type} {n : Nat} (digests : ByteArray → BindingDigest)
    (keys : Fin n → Out → ScalarKey ⊕ LogicalDeviceKey)
    (P : OracleComp (Signing.NativeMixedWithSigner ScalarKey LogicalDeviceKey Device
      P256Scalar ByteArray + DigestPort) Out) :
    simulateQ (resolve (Aux := DigestPort) digests) (decorateOpen keys P) =
      Signing.decorateSignedMixed keys (simulateQ (resolve (Aux := DigestPort) digests) P) := by
  unfold decorateOpen Signing.decorateSignedMixed Signing.translateSignedMixed
  simp only [simulateQ_bind, relayPure_fixed, resolve_embed, simulateQ_pure]

end DeviceBinding.InnerDigestNative

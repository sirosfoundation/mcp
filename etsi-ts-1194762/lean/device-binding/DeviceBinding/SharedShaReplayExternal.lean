-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayFixed

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd

abbrev PublicPhysical := Physical + InnerDigestNative.DigestPort

private def rawPhysical : QueryImpl Raw (OracleComp PublicPhysical)
  | .inl n => PublicPhysical.query (.inl (.inl n))
  | .inr key => PublicPhysical.query (.inr key)

private def externalImpl (shake : ByteArray → Prefix128) : QueryImpl Client (OracleComp PublicPhysical)
  | .inl t => PublicPhysical.query (.inl t)
  | .inr (.inl (.inl key)) => PublicPhysical.query (.inr key)
  | .inr (.inl (.inr (dst, msg))) => bbsScalarView <$> simulateQ rawPhysical (nativeExpand msg dst)
  | .inr (.inr key) => pure (shake key)

/-- Leave the exact physical message queries open for the ECDSA challenger.
Only scalar XMD and the supplied separate SHAKE function are compiled here;
all raw SHA addresses remain publicly queryable during every callback. -/
def lowerExternal {Out : Type} (shake : ByteArray → Prefix128) (P : OracleComp Client Out) :
    OracleComp PublicPhysical Out := simulateQ (externalImpl shake) P

private theorem externalStep_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (t : Client.Domain) :
    simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) shaFn) (externalImpl shake t) =
      fixedClientImpl shaFn shake t := by
  rcases t with t | ((key | ⟨dst, msg⟩) | key) <;>
    simp [externalImpl, Signing.ReplayAuxiliary.resolve, fixedClientImpl, nativeExpand, expand, rawPhysical, raw, fixedExpand]

/-- Resolving its single raw SHA port recovers the open physical game with
recomputed scalar XMD. Physical signing requests are preserved verbatim. -/
theorem lowerExternal_fixed {Out : Type} (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client Out) :
    simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) shaFn) (lowerExternal shake P) =
      fixedClient shaFn shake P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [lowerExternal, fixedClient, simulateQ_bind, simulateQ_spec_query, externalStep_fixed] at ih ⊢
    exact bind_congr ih

/-- The public-key-only late adversary. Its usual chronological signing
challenger can be supplied externally, while the callback coordinator sees
the public raw SHA oracle selected for that invocation. -/
def externalLateAdversary (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (Q : P256Point) : OracleComp PublicPhysical (ByteArray × Signing.Signature P256Scalar) := do
  let (target, st) ← lowerExternal shake (client.original Q)
  let signature ← lowerExternal shake (client.replays Q st)
  pure (Signing.lateSignatureOutput fallback target signature)

theorem externalLateAdversary_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (Q : P256Point) :
    simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) shaFn)
      (externalLateAdversary shake client fallback Q) =
      Signing.lateForgeryReduction (client.fixed shaFn shake) fallback Q := by
  simp only [externalLateAdversary, Signing.lateForgeryReduction, ReplayClient.fixed,
    simulateQ_bind, simulateQ_pure, lowerExternal_fixed]

end DeviceBinding.SharedShaReplay

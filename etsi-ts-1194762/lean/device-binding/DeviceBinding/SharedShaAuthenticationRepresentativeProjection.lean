-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAuthenticationRepresentativeAverage
import DeviceBinding.SharedShaReplayFusion
import DeviceBinding.SharedShaReplayLateWin

/-! # The audited representative trace projects to the ordinary late client -/

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec ENNReal SharedShaXmd

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private def attachByteLog {A : Type} (out : A × RepresentativeTrace) : A × SigningLog :=
  (out.1, messageLog out.2)

private theorem byteProgram_bind_audit {A B : Type} (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (next : A → OracleComp PublicPhysical B) (log : SigningLog) :
    byteSigningProgram secret (P >>= next) log = byteSigningProgram secret P log >>= fun z =>
      byteSigningProgram secret (next z.1) z.2 := by
  simp only [byteSigningProgram, simulateQ_bind, StateT.run_bind]

private theorem auditedStep_messageLog (secret : P256Scalar) (t : PublicPhysical.Domain)
    (trace : RepresentativeTrace) :
    attachByteLog <$> auditedRawClient secret (PublicPhysical.query t) trace =
      byteSigningProgram secret (PublicPhysical.query t) (messageLog trace) := by
  rcases t with (n | message) | key
  · rw [auditedRawClient_coin, Functor.map_map]
    rfl
  · rw [auditedRawClient_sign, byteSigningProgram, simulateQ_spec_query]
    simp only [map_bind, map_pure, attachByteLog, recorded_messageLog]
    rfl
  · rw [auditedRawClient_sha, Functor.map_map]
    rfl

/-- Erasing the representative field from each successful response gives
the ordinary closed byte-signing client, including its chronology and all
observations that can affect later callbacks. -/
theorem auditedRawClient_messageLog {A : Type} (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (trace : RepresentativeTrace) :
    attachByteLog <$> auditedRawClient secret P trace = byteSigningProgram secret P (messageLog trace) := by
  induction P using OracleComp.inductionOn generalizing trace with
  | pure _ => rfl
  | query_bind t next ih =>
      rw [auditedRawClient_bind, byteProgram_bind_audit, map_bind, ← auditedStep_messageLog, bind_map_left]
      exact bind_congr fun z => ih z.1 z.2

private def lateByteOutput (fallback : ByteArray) (out : LateObservation) :
    (ByteArray × P256Scalar × Signing.Signature P256Scalar) × SigningLog :=
  let candidate := Signing.lateSignatureOutput fallback out.1.target out.1.signature
  ((candidate.1, InnerDigestSigning.p256Representative out.2, candidate.2), out.1.allLog)

/-- The successful final candidate, representative and complete byte log
of the audited run are exactly the ordinary SHA-backed late client's output. -/
theorem auditedLateRaw_byte_projection (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) :
    attachByteLog <$> auditedLateRaw secret shake client fallback (secret • p256Generator) =
      lateByteOutput fallback <$> lateProgram secret shake client fallback := by
  unfold auditedLateRaw lateProgram
  simp only [map_bind]
  have originalMap : attachByteLog <$> auditedRawClient secret
      (lowerExternal shake (client.original (secret • p256Generator))) [] =
      byteSigningProgram secret (lowerExternal shake (client.original (secret • p256Generator))) [] :=
    auditedRawClient_messageLog secret (lowerExternal shake (client.original (secret • p256Generator))) []
  rw [← byteSigningProgram_lowerExternal secret shake (client.original (secret • p256Generator)) [],
    ← originalMap, bind_map_left]
  refine bind_congr fun z => ?_
  rcases z with ⟨⟨target, state⟩, originalTrace⟩
  simp only [attachByteLog]
  rw [← byteSigningProgram_lowerExternal secret shake (client.replays (secret • p256Generator) state)
      (messageLog originalTrace),
    ← auditedRawClient_messageLog secret (lowerExternal shake (client.replays (secret • p256Generator) state))
      originalTrace, bind_map_left]
  refine bind_congr fun z => ?_
  rcases z with ⟨signature, fullTrace⟩
  rfl

/-- Charging the original and capped replay callbacks also charges the
audited compiler. The final candidate digest contributes one extra read. -/
theorem auditedLateRaw_sha_budget (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (qOriginal qReplays : Nat)
    (hOriginal : PFunctor.FreeM.IsChargeBound
      (client.original (secret • p256Generator)) clientShaCharge qOriginal)
    (hReplays : ∀ state, PFunctor.FreeM.IsChargeBound
      (client.replays (secret • p256Generator) state) clientShaCharge qReplays) :
    IsQueryBoundP (auditedLateRaw secret shake client fallback (secret • p256Generator))
      rawShaQuery (qOriginal + qReplays + 1) := by
  have ordinary := lateProgram_sha_budget secret shake client fallback qOriginal qReplays hOriginal hReplays
  rw [← isQueryBoundP_map_iff (f := attachByteLog), auditedLateRaw_byte_projection, isQueryBoundP_map_iff]
  exact ordinary

private theorem tableRun_map_audit {A B : Type} (P : OracleComp Raw A) (f : A → B) (table : Cache) :
    f <$> Signing.Table.run (fun _ => $ᵗ BindingDigest) P table =
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (f <$> P) table := by
  simp only [Signing.Table.run, simulateQ_map, StateT.run_map, Functor.map_map]

/-- The byte-strong event in ordinary audited execution equals the original
ordinary late-client strong score over the same shared table. -/
theorem auditedLateRaw_byteWin_eq_ordinary (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) :
    let Q := secret • p256Generator
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (auditedLateRaw secret shake client fallback Q) table}[
      auditedCandidateByteWin Q z] =
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (lateProgram secret shake client fallback) table}[
      observedStrongWin secret fallback z] := by
  intro Q
  have law : attachByteLog <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (auditedLateRaw secret shake client fallback Q) table =
    lateByteOutput fallback <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (lateProgram secret shake client fallback) table := by
    rw [tableRun_map_audit, tableRun_map_audit, auditedLateRaw_byte_projection]
  let projected (out : (ByteArray × P256Scalar × Signing.Signature P256Scalar) × SigningLog) :=
    Signing.StrongWin p256XModOrder p256Generator Q (fun _ => out.1.2.1) out.2 out.1.1 out.1.2.2
  have eq := congrArg (fun draw => Pr{let z ← draw}[projected z]) law
  unfold auditedCandidateByteWin observedStrongWin
  simpa only [prEvent_map, projected, attachByteLog, lateByteOutput] using eq

end DeviceBinding.SharedShaReplay

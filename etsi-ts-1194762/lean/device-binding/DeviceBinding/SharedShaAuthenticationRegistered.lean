-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAuthenticationSchedule
import DeviceBinding.SharedShaCanonicalB0
import DeviceBinding.SharedShaReplayRegistered
import DeviceBinding.SharedShaTargetOracle

/-! # Public SHA game transitions for the registered device client -/

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec ENNReal SharedShaXmd Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out Pre Nonce : Type} {limbs coreCount L : Nat}
variable {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)

-- The constructor-name linter unfolds the large concrete registration client.
set_option linter.constructorNameAsVariable false in
/-- Quantitative first-block programming for the actual public registered
authentication pass. The event uses the retained verifier observation and
the physical original signing log, with the original nonce and issuer. -/
theorem registeredPublicSha_pr_le_target
    (GT HT : Tom) (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n))
    (encodeNonce : Nonce → ByteArray) (k : I.K) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) Pre)
    (P : Pre → Nonce → SharedDeviceProver limbs cfg.reps Out)
    (shake : ByteArray → Prefix128) (q : Nat)
    (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table) :
    let source := registeredOriginal (profile := profile) pg verifier parsed k width signedIndex pre P shake
    let programmed := Signing.Table.run (fun _ => $ᵗ Word48)
      (targetClient readAuthenticationB0 source table) (fun _ => none)
    let win := fun (trace : Nonce × List (Fin L → BLSScalar) ×
      (InnerDigestNative.Observation Out limbs cfg.reps × SigningLog)) =>
      registeredScore (profile := profile) pg (verifier trace.1)
      GT HT valid k schemaWidth (encodeNonce trace.1) trace.2.2 = true
    IsQueryBoundP source rawShaQuery q →
    Pr{let trace ← Signing.Table.run (fun _ => $ᵗ BindingDigest) source table}[win trace] ≤
      Pr{let result ← programmed}[∃ trace, result.1 = some trace ∧ win trace] +
        (q : ℝ≥0∞) * stageLoss (keys.card + 4 * q) 0 := by
  intro source programmed win hq
  dsimp only [programmed]
  generalize hclient : source = client at hq ⊢
  exact (publicSha_externalTargets client q hq table keys hc win).1

omit [SampleableType Nonce] [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Compare the successful programmed replay callback to its physical
strong-forgery experiment. This event uses the final candidate's digest
and the complete chronological physical signing log. -/
theorem replayStrongSha_target_pr_le_public
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (q : Nat)
    (hq : IsQueryBoundP (strongProgram secret shake client fallback) rawShaQuery q)
    (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table) :
    let source := strongProgram secret shake client fallback
    let programmed := Signing.Table.run (fun _ => $ᵗ Word48)
      (targetClient readAuthenticationB0 source table) (fun _ => none)
    Pr{let result ← programmed}[result.1 = some true] ≤
      Pr{let won ← Signing.Table.run (fun _ => $ᵗ BindingDigest) source table}[won = true] +
        (q : ℝ≥0∞) * stageLoss (keys.card + 4 * q) 0 := by
  intro source programmed
  simpa only [exists_eq_right] using
    (publicSha_externalTargets source q hq table keys hc (· = true)).2

omit [SampleableType Nonce] [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The complete original, capped physical replays and final candidate
digest lookup preserve an earlier successful XMD programming. A subsequent
public recomputation gives the original target using the resulting SHA table. -/
theorem lateProgram_preserves_programmed_target
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) {table : Cache} {msg dst : ByteArray} {target : Word48}
    {programmed : ExpansionResult}
    (hprogram : programmed ∈ support (programTarget table msg dst target))
    (hsuccess : programmed.1 ≠ none)
    {out : (Signing.LateOutcome P256Scalar P256Point ByteArray × BindingDigest) × Cache}
    (hrun : out ∈ support (runPublic (lateProgram secret shake client fallback) programmed.2)) :
    runPublic (expand msg dst) out.2 = pure (target, out.2) :=
  programTarget_public_requery hprogram hsuccess (runPublic_extends _ _ _ hrun)

omit [SampleableType Nonce] [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The programmed late experiment carries the original signing log and SHA
cache into the actual capped replay program. Recovery and the final candidate
lookup use the cache returned by those replays. A programming refusal
terminates the same physical sequence at the point where it occurs. -/
theorem programmedLateProgram_run
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (table : Cache) :
    runAuthenticationSha readAuthenticationB0 true (lateProgram secret shake client fallback) table = (do
      let Q := secret • p256Generator
      let (original, table) ← runAuthenticationSha readAuthenticationB0 true
        (lowerRaw (compileMarked secret shake (client.original Q) [])) table
      match original with
      | none => pure (none, table)
      | some ((target, state), originalLog) =>
        let (replays, table) ← runAuthenticationSha readAuthenticationB0 true
          (lowerRaw (compileMarked secret shake (client.replays Q state) originalLog)) table
        match replays with
        | none => pure (none, table)
        | some (signature, allLog) =>
          let candidate := Signing.lateSignatureOutput fallback target signature
          let (digest, table) ← runAuthenticationSha readAuthenticationB0 true (raw candidate.1) table
          pure (digest.map (fun d => (⟨target, signature, originalLog, allLog⟩, d)), table)) := by
  simp only [lateProgram, runAuthenticationSha_bind, runAuthenticationSha_pure]
  refine bind_congr fun initial => ?_
  cases initial.1 with
  | none => rfl
  | some original =>
      obtain ⟨⟨target, state⟩, originalLog⟩ := original
      refine bind_congr fun replay => ?_
      cases replay.1 with
      | none => rfl
      | some outcome =>
          obtain ⟨signature, allLog⟩ := outcome
          refine bind_congr fun last => ?_
          cases last.1 <;> rfl

end DeviceBinding.SharedShaReplay

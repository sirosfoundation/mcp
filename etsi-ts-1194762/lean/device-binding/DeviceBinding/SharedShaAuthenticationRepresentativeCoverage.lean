-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAuthenticationBudget
import DeviceBinding.SharedShaAuthenticationRepresentativeCollision

/-! # The real late candidate and successful signer requests are covered -/

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec ENNReal SharedShaXmd

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

/-- Every successful signing response has a digest in the retained raw table. -/
def MessageLogCovered (log : SigningLog) (table : Cache) : Prop :=
  ∀ entry ∈ log, ∃ digest, table entry.1 = some digest

private theorem runPublic_read_cell (key : ByteArray) (table : Cache)
    (z : BindingDigest × Cache) (hz : z ∈ support (runPublic (raw key) table)) :
    z.2 key = some z.1 := by
  simp only [runPublic, raw, simulateQ_spec_query, Signing.Table.impl, StateT.run] at hz
  cases h : table key with
  | some digest =>
      simp only [h, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact h
  | none =>
      simp only [h, support_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      change Function.update table key (some _) key = some _
      exact Function.update_self _ _ _

private theorem runPublic_map_output {A B : Type} (P : OracleComp Raw A) (f : A → B) (table : Cache) :
    runPublic (f <$> P) table = (fun z => (f z.1, z.2)) <$> runPublic P table := by
  simp only [runPublic, simulateQ_map, StateT.run_map]

private theorem runClient_map_log {A : Type} (P : OracleComp Raw A) (log : SigningLog) (table : Cache)
    (z : (A × SigningLog) × Cache)
    (hz : z ∈ support (runPublic ((fun a => (a, log)) <$> P) table)) : z.1.2 = log := by
  rw [runPublic_map_output, support_map] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

private theorem runClient_step_coverage (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (t : Client.Domain) (log : SigningLog) (table : Cache) (covered : MessageLogCovered log table)
    (z : (Client.Range t × SigningLog) × Cache)
    (hz : z ∈ support (runClient secret shake (Client.query t) log table)) :
    MessageLogCovered z.1.2 z.2 := by
  have oldCovered : MessageLogCovered log z.2 := by
    intro entry h
    obtain ⟨d, hv⟩ := covered entry h
    exact ⟨d, runClient_extends secret shake _ _ _ _ hz _ _ hv⟩
  rcases t with (n | message) | ((key | ⟨dst, text⟩) | key)
  · have hm : z.1.2 = log := runClient_map_log
        (Raw.query (.inl n) : OracleComp Raw (Fin (n + 1))) log table z hz
    rwa [hm]
  · change z ∈ support (runClient secret shake (sign message) log table) at hz
    rw [runClient_sign, mem_support_bind_iff] at hz
    obtain ⟨rawReply, hRaw, hz⟩ := hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨reply, _, hz⟩ := hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst z
    cases reply with
    | none => exact oldCovered
    | some signature =>
        intro entry h
        have he : entry ∈ log ∨ entry = (message, signature) := by
          simpa only [Signing.advanceLog, List.mem_append, List.mem_singleton] using h
        rcases he with prior | rfl
        · exact oldCovered entry prior
        · exact ⟨rawReply.1, runPublic_read_cell message table rawReply hRaw⟩
  · change z ∈ support (runClient secret shake (sha key) log table) at hz
    have rawCode : lowerRaw (compileMarked secret shake (sha key) log) =
        (fun d => (d, log)) <$> raw key := by
      rw [compile_sha]
      simp only [lowerRaw, simulateQ_map, simulateQ_spec_query, raw]
      rfl
    have hm : z.1.2 = log := runClient_map_log (raw key) log table z (by
      simpa only [runClient, rawCode] using hz)
    rwa [hm]
  · change z ∈ support (runClient secret shake (scalar (dst, text)) log table) at hz
    have rawCode : lowerRaw (compileMarked secret shake (scalar (dst, text)) log) =
        (fun d => (d, log)) <$> (bbsScalarView <$> nativeExpand text dst) := by
      rw [compile_scalar]
      simp only [lowerRaw, simulateQ_map, simulateQ_spec_query]
      rfl
    have hm : z.1.2 = log := runClient_map_log (bbsScalarView <$> nativeExpand text dst) log table z (by
      simpa only [runClient, rawCode] using hz)
    rwa [hm]
  · change z ∈ support (pure ((shake key, log), table) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact covered

theorem runClient_log_coverage {A : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (log : SigningLog) (table : Cache) (covered : MessageLogCovered log table)
    (z : (A × SigningLog) × Cache) (hz : z ∈ support (runClient secret shake P log table)) :
    MessageLogCovered z.1.2 z.2 := by
  induction P using OracleComp.inductionOn generalizing log table z with
  | pure out =>
      change z ∈ support (pure ((out, log), table) : ProbComp _) at hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact covered
  | query_bind t next ih =>
      rw [runClient_bind, mem_support_bind_iff] at hz
      obtain ⟨step, hstep, hz⟩ := hz
      exact ih step.1.1 step.1.2 step.2 (runClient_step_coverage secret shake t log table covered step hstep) z hz

/-- The actual final candidate digest and all successful original and replay
messages are installed in the same ordinary SHA table. -/
theorem lateProgram_log_and_candidate_coverage (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache)
    (z : (Signing.LateOutcome P256Scalar P256Point ByteArray × BindingDigest) × Cache)
    (hz : z ∈ support (runPublic (lateProgram secret shake client fallback) table)) :
    MessageLogCovered z.1.1.allLog z.2 ∧
      z.2 (Signing.lateSignatureOutput fallback z.1.1.target z.1.1.signature).1 = some z.1.2 := by
  rw [lateProgram_run, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨⟨target, state⟩, firstLog⟩, firstTable⟩, hFirst, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨⟨⟨signature, fullLog⟩, replayTable⟩, hReplay, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨rawReply, hRaw, hz⟩ := hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  subst z
  have firstCovered : MessageLogCovered firstLog firstTable :=
    runClient_log_coverage secret shake _ [] table (by simp [MessageLogCovered]) _ hFirst
  have fullCovered : MessageLogCovered fullLog replayTable :=
    runClient_log_coverage secret shake _ firstLog firstTable firstCovered _ hReplay
  have grow := runPublic_extends _ _ _ hRaw
  refine ⟨fun entry h => ?_, runPublic_read_cell _ replayTable rawReply hRaw⟩
  obtain ⟨digest, value⟩ := fullCovered entry h
  exact ⟨digest, grow _ _ value⟩

/-- The freshness-relevant alias event in an ordinary physical late run.
Only signatures equivalent to the candidate count, and the original byte
addresses must differ. -/
def lateOrdinaryRepresentativeAlias (fallback : ByteArray)
    (z : (Signing.LateOutcome P256Scalar P256Point ByteArray × BindingDigest) × Cache) : Prop :=
  let candidate := Signing.lateSignatureOutput fallback z.1.1.target z.1.1.signature
  ∃ entry ∈ z.1.1.allLog, entry.1 ≠ candidate.1 ∧
    InnerDigestSigning.p256Representative ((z.2 entry.1).getD 0) =
      InnerDigestSigning.p256Representative z.1.2 ∧ Signing.UpToSign entry.2 candidate.2

/-- In the ordinary shared raw-SHA replay experiment, the distinct-message
alias needed for representative freshness is covered by the adaptive
birthday bound. Both compared byte keys are actually installed. -/
theorem lateProgram_ordinary_representative_alias_le
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (q : Nat) (hq : DistinctShaBudget (lateProgram secret shake client fallback) q ∅) :
    Pr{let z ← runPublic (lateProgram secret shake client fallback) (fun _ => none)}[
      lateOrdinaryRepresentativeAlias fallback z] ≤
      ((q * (q - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  refine (prEvent_mono_of_support _ _ _ (fun z hz hAlias => ?_)).trans
    (ordinarySha_representative_birthday _ q hq)
  obtain ⟨logCovered, candidateCached⟩ := lateProgram_log_and_candidate_coverage secret shake client fallback _ z hz
  obtain ⟨entry, present, distinct, sameRep, _⟩ := hAlias
  obtain ⟨digest, cached⟩ := logCovered entry present
  refine ⟨entry.1, _, digest, z.1.2, distinct, cached, candidateCached, ?_⟩
  simpa only [cached, Option.getD_some] using sameRep

end DeviceBinding.SharedShaReplay

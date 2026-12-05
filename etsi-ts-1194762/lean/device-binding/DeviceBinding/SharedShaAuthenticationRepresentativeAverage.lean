-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAuthenticationRepresentativeCoverage

/-! # Averaging the actual representative late client over XMD targets -/

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec ENNReal MeasureTheory SharedShaXmd

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

abbrev RepresentativeEndpointOutcome :=
  RepresentativeLateResult × Signing.Log P256Scalar P256Scalar

private def targetAnswers (table : TargetCache) (key : TargetKey) : Word48 :=
  (table key).getD default

private noncomputable def targetPresample (keys : List TargetKey) : ProbComp TargetCache :=
  Signing.Table.prefill (fun _ => $ᵗ Word48) keys (fun _ => none)

/-- Run the representative late experiment with uniform independent XMD
targets for a finite cover of the emitted target addresses. -/
noncomputable def averagedRepresentativeLate (keys : List TargetKey) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (Q : P256Point) (table : Cache) : ProbComp RepresentativeEndpointOutcome := do
  let targets ← targetPresample keys
  runRepresentativeEndpoint (targetAnswers targets) secret
    (externalRepresentativeLate shake client fallback Q table) []

/-- The successful candidate-and-audit event in the actual representative
client has the exact law of the external lazy target compiler. -/
theorem averagedRepresentativeLate_event (keys : List TargetKey) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (Q : P256Point) (table : Cache)
    (covered : IsQueryBoundP (targetClient readAuthenticationB0 (auditedLateRaw secret shake client fallback Q) table)
      (fun t => Signing.Table.outside keys t = true) 0)
    (event : AuditedLateCandidate → Prop) :
    let target := targetClient readAuthenticationB0 (auditedLateRaw secret shake client fallback Q) table
    Pr{let z ← averagedRepresentativeLate keys secret shake client fallback Q table}[
      ∃ candidate, z.1.candidate = some candidate ∧ event (candidate, z.1.fullTrace)] =
        Pr{let z ← Signing.Table.run (fun _ => $ᵗ Word48) target (fun _ => none)}[
          ∃ out, z.1 = some out ∧ event out] := by
  intro target
  let : MeasurableSpace TargetCache := ⊤
  have fixed := Signing.Table.fixedTable (fun _ => $ᵗ Word48) target keys default covered
  rw [← fixed.prEvent_eq]
  unfold averagedRepresentativeLate
  change Pr{let z ← targetPresample keys >>= _}[_] = Pr{let z ← targetPresample keys >>= _}[_]
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_congr fun sampled => ?_
  exact externalRepresentativeLate_event_fusion_fixed (targetAnswers sampled) secret
    shake client fallback Q table event

private theorem emptyRawCover : Covers (∅ : Finset ByteArray) (fun _ => none) := by
  intro _ impossible
  exact (impossible rfl).elim

private theorem indexedAlias (out : RepresentativeLateResult) :
    representativeLateAlias out ↔ ∃ candidate, out.candidate = some candidate ∧
      auditedCandidateAlias (candidate, out.fullTrace) := by
  constructor
  · rintro ⟨message, representative, signature, candidate, hAlias⟩
    exact ⟨(message, representative, signature), candidate, hAlias⟩
  · rintro ⟨⟨message, representative, signature⟩, candidate, hAlias⟩
    exact ⟨message, representative, signature, candidate, hAlias⟩

private theorem indexedByteWin (Q : P256Point) (out : RepresentativeLateResult) :
    (∃ candidate, out.candidate = some candidate ∧ auditedCandidateByteWin Q (candidate, out.fullTrace)) ↔
      representativeLateByteWin Q out := by
  constructor
  · rintro ⟨⟨message, representative, signature⟩, candidate, hWin⟩
    exact ⟨message, representative, signature, candidate, hWin⟩
  · rintro ⟨message, representative, signature, candidate, hWin⟩
    exact ⟨(message, representative, signature), candidate, hWin⟩

/-- The precise alias event of the actual representative late client has
only the ordinary raw-SHA birthday term plus the external-target hop, once
the targets are averaged. The original, replay and candidate bytes are
covered by the ordinary audited program. -/
theorem averagedRepresentativeLate_alias_le (keys : List TargetKey) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (Q : P256Point) (q : Nat)
    (hq : IsQueryBoundP (auditedLateRaw secret shake client fallback Q) rawShaQuery q)
    (covered : IsQueryBoundP
      (targetClient readAuthenticationB0 (auditedLateRaw secret shake client fallback Q) (fun _ => none))
      (fun t => Signing.Table.outside keys t = true) 0) :
    Pr{let z ← averagedRepresentativeLate keys secret shake client fallback Q (fun _ => none)}[
      representativeLateAlias z.1] ≤
      ((q * (q - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (q : ℝ≥0∞) * stageLoss (4 * q) 0 := by
  let P := auditedLateRaw secret shake client fallback Q
  have compare := (publicSha_externalTargets P q hq (fun _ => none) ∅ emptyRawCover auditedCandidateAlias).2
  have birthday := auditedLateRaw_representative_alias_le secret shake client fallback Q q
    (distinctShaBudget_of_rawCount P q hq ∅)
  have overlay := averagedRepresentativeLate_event keys secret shake client fallback Q
    (fun _ => none) covered auditedCandidateAlias
  have observe := prEvent_congr
    (averagedRepresentativeLate keys secret shake client fallback Q (fun _ => none))
    (fun z => representativeLateAlias z.1)
    (fun z => ∃ candidate, z.1.candidate = some candidate ∧ auditedCandidateAlias (candidate, z.1.fullTrace))
    (fun z => indexedAlias z.1)
  rw [observe, overlay]
  refine compare.trans (add_le_add ?_ ?_)
  · change Pr{let z ← (Prod.fst <$> runPublic P (fun _ => none))}[auditedCandidateAlias z] ≤ _
    rw [prEvent_map]
    exact birthday
  · simp

/-- This adversary uses an identity-hash representative signing interface.
The finite target presample is private, and the adversary receives only the
public key and representative signing replies from the endpoint. -/
noncomputable def presampledRepresentativeAdversary (keys : List TargetKey) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) (Q : P256Point) :
    OracleComp RepresentativeSigning (P256Scalar × Signing.Signature P256Scalar) := do
  let targets ← liftComp (targetPresample keys) RepresentativeSigning
  fixedTargetRepresentativeAdversary (targetAnswers targets) shake client fallback table Q

private theorem runEndpoint_lift_coins {A : Type} (secret : P256Scalar) (draw : ProbComp A)
    (log : Signing.Log P256Scalar P256Scalar) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (liftComp draw RepresentativeSigning)).run log = (fun coin => (coin, log)) <$> draw := by
  rw [OracleComp.liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t st
  rw [OracleComp.liftComp_query]
  change (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
    (liftM (RepresentativeSigning.query (.inl t)) : OracleComp RepresentativeSigning (unifSpec.Range t))).run st = _
  rw [simulateQ_spec_query]
  exact Signing.signingCoins_run p256XModOrder p256Generator id secret t st

private theorem runPresampledRepresentativeAdversary (keys : List TargetKey) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (Q : P256Point) (table : Cache) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (presampledRepresentativeAdversary keys shake client fallback table Q)).run [] =
    targetPresample keys >>= fun sampled =>
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
        (fixedTargetRepresentativeAdversary (targetAnswers sampled) shake client fallback table Q)).run [] := by
  simp only [presampledRepresentativeAdversary, simulateQ_bind, StateT.run_bind, runEndpoint_lift_coins,
    bind_map_left]

private theorem averagedEvents_add {A B C : Type} (draw : ProbComp A) (source : A → ProbComp B)
    (dest : A → ProbComp C) (first bad : B → Prop) (win : C → Prop)
    (bounded : ∀ a, Pr{let z ← source a}[first z] ≤
      Pr{let z ← dest a}[win z] + Pr{let z ← source a}[bad z]) :
    Pr{let z ← draw >>= source}[first z] ≤
      Pr{let z ← draw >>= dest}[win z] + Pr{let z ← draw >>= source}[bad z] := by
  let : MeasurableSpace A := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete draw source first,
    prEvent_bind_eq_lintegral_of_discrete draw dest win,
    prEvent_bind_eq_lintegral_of_discrete draw source bad]
  exact (lintegral_mono bounded).trans_eq (lintegral_add_right _ Measurable.of_discrete)

theorem averagedRepresentativeLate_byteWin_le_identityStrong_and_alias
    (keys : List TargetKey) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) :
    let Q := secret • p256Generator
    let strong := (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (presampledRepresentativeAdversary keys shake client fallback table Q)).run []
    Pr{let z ← averagedRepresentativeLate keys secret shake client fallback Q table}[representativeLateByteWin Q z.1] ≤
      Pr{let z ← strong}[Signing.StrongWin p256XModOrder p256Generator Q id z.2 z.1.1 z.1.2] +
        Pr{let z ← averagedRepresentativeLate keys secret shake client fallback Q table}[representativeLateAlias z.1] := by
  intro Q strong
  rw [show strong = (targetPresample keys >>= fun sampled =>
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (fixedTargetRepresentativeAdversary (targetAnswers sampled) shake client fallback table Q)).run [])
      from runPresampledRepresentativeAdversary keys secret shake client fallback Q table]
  unfold averagedRepresentativeLate
  refine averagedEvents_add _ _ _ _ _ _ fun sampled => ?_
  exact externalRepresentativeLate_messageWin_le_strong_plus_alias
    (targetAnswers sampled) secret shake client fallback table

/-- Quantitative comparison for the audited ordinary late client and the
identity-hash representative experiment. Both programming hops use the
full audited raw query budget. The alias loss only concerns this ordinary
single-table execution and its averaged target simulator. -/
theorem ordinaryAuditedLate_byteWin_le_identityStrong
    (keys : List TargetKey) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (q : Nat)
    (hq : IsQueryBoundP (auditedLateRaw secret shake client fallback (secret • p256Generator)) rawShaQuery q)
    (covered : IsQueryBoundP (targetClient readAuthenticationB0
      (auditedLateRaw secret shake client fallback (secret • p256Generator)) (fun _ => none))
      (fun t => Signing.Table.outside keys t = true) 0) :
    let Q := secret • p256Generator
    let P := auditedLateRaw secret shake client fallback Q
    let strong := (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (presampledRepresentativeAdversary keys shake client fallback (fun _ => none) Q)).run []
    Pr{let out ← Signing.Table.run (fun _ => $ᵗ BindingDigest) P (fun _ => none)}[auditedCandidateByteWin Q out] ≤
      Pr{let z ← strong}[Signing.StrongWin p256XModOrder p256Generator Q id z.2 z.1.1 z.1.2] +
        ((q * (q - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        2 * ((q : ℝ≥0∞) * stageLoss (4 * q) 0) := by
  intro Q P strong
  have compare := (publicSha_externalTargets P q hq (fun _ => none) ∅ emptyRawCover (auditedCandidateByteWin Q)).1
  have law := averagedRepresentativeLate_event keys secret shake client fallback Q (fun _ => none)
    covered (auditedCandidateByteWin Q)
  dsimp only at law
  have observe := prEvent_congr
    (averagedRepresentativeLate keys secret shake client fallback Q (fun _ => none))
    (fun z => ∃ candidate, z.1.candidate = some candidate ∧ auditedCandidateByteWin Q (candidate, z.1.fullTrace))
    (fun z => representativeLateByteWin Q z.1) (fun z => indexedByteWin Q z.1)
  rw [observe] at law
  rw [← law, Finset.card_empty, Nat.zero_add] at compare
  have comparison := averagedRepresentativeLate_byteWin_le_identityStrong_and_alias
    keys secret shake client fallback (fun _ => none)
  have aliasBound := averagedRepresentativeLate_alias_le keys secret shake client fallback Q q hq covered
  refine compare.trans ((add_le_add (comparison.trans (add_le_add le_rfl aliasBound)) le_rfl).trans_eq ?_)
  rw [two_mul ((q : ℝ≥0∞) * stageLoss (4 * q) 0)]
  ac_rfl

end DeviceBinding.SharedShaReplay

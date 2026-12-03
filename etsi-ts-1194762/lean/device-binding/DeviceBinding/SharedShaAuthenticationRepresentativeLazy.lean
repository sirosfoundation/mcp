-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAuthenticationRepresentativeProjection

/-! # On-demand XMD targets in the representative signing experiment -/

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec ENNReal SharedShaXmd

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

abbrev RepresentativeSigningLog := Signing.Log P256Scalar P256Scalar

private noncomputable def targetResolver :
    QueryImpl TargetRepresentative (StateT TargetCache (OracleComp RepresentativeSigning))
  | .inl (.inl n) => StateT.lift (RepresentativeSigning.query (.inl n))
  | .inl (.inr key) => fun table => match table key with
      | some value => pure (value, table)
      | none => (fun value => (value, Function.update table key (some value))) <$>
          liftComp ($ᵗ Word48) RepresentativeSigning
  | .inr representative => StateT.lift (RepresentativeSigning.query (.inr representative))

private noncomputable def closeSigning (secret : P256Scalar) :
    QueryImpl TargetRepresentative (StateT RepresentativeSigningLog (OracleComp TargetPort))
  | .inl query => StateT.lift (TargetPort.query query)
  | .inr representative => fun log => do
      let reply ← liftComp (Signing.randomizedSign p256XModOrder p256Generator secret representative) TargetPort
      pure (reply, (Signing.advanceLog (0, log) representative reply).2)

private noncomputable def closed {A : Type} (secret : P256Scalar) (P : OracleComp TargetRepresentative A)
    (log : RepresentativeSigningLog) : OracleComp TargetPort (A × RepresentativeSigningLog) :=
  (simulateQ (closeSigning secret) P).run log

private noncomputable def lazyResolve {A : Type} (P : OracleComp TargetRepresentative A) (table : TargetCache) :
    OracleComp RepresentativeSigning A := Prod.fst <$> (simulateQ targetResolver P).run table

private theorem closed_bind {A B : Type} (secret : P256Scalar) (P : OracleComp TargetRepresentative A)
    (next : A → OracleComp TargetRepresentative B) (log : RepresentativeSigningLog) :
    closed secret (P >>= next) log = closed secret P log >>= fun z => closed secret (next z.1) z.2 := by
  simp only [closed, simulateQ_bind, StateT.run_bind]

private theorem lazyResolve_query_bind {A : Type} (t : TargetRepresentative.Domain)
    (next : (TargetRepresentative.Range t) → OracleComp TargetRepresentative A) (table : TargetCache) :
    lazyResolve (TargetRepresentative.query t >>= next) table = (targetResolver t).run table >>= fun z =>
      lazyResolve (next z.1) z.2 := by
  simp only [lazyResolve, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]

private theorem simulateSigning_coins {A : Type} (secret : P256Scalar) (P : ProbComp A)
    (log : RepresentativeSigningLog) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (liftComp P RepresentativeSigning)).run log = (fun coin => (coin, log)) <$> P := by
  rw [OracleComp.liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t st
  rw [OracleComp.liftComp_query]
  change (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
    (liftM (RepresentativeSigning.query (.inl t)) : OracleComp RepresentativeSigning (unifSpec.Range t))).run st = _
  rw [simulateQ_spec_query]
  exact Signing.signingCoins_run p256XModOrder p256Generator id secret t st

private theorem fixedTarget_coins {A : Type} (answers : TargetKey → Word48) (P : ProbComp A) :
    simulateQ (Signing.Table.fixed answers) (liftComp P TargetPort) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
      simp only [liftComp_bind, OracleComp.liftComp_query, simulateQ_bind]
      exact bind_congr ih

private theorem lazyTarget_coins {A B : Type} (P : ProbComp A) (next : A → OracleComp TargetPort B)
    (table : TargetCache) :
    Signing.Table.run (fun _ => $ᵗ Word48) (liftComp P TargetPort >>= next) table =
      P >>= fun a => Signing.Table.run (fun _ => $ᵗ Word48) (next a) table := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t rest ih =>
      have coin : liftComp (unifSpec.query t : ProbComp (Fin (t + 1))) TargetPort =
          TargetPort.query (.inl t) := rfl
      simp only [liftComp_bind, coin, bind_assoc, Signing.Table.run, simulateQ_bind,
        simulateQ_spec_query, StateT.run_bind, Signing.Table.impl, StateT.run_lift, map_bind, pure_bind]
      refine bind_congr fun v => ?_
      simpa only [Signing.Table.run, simulateQ_bind, StateT.run_bind, map_bind] using ih v

private theorem closed_coin (secret : P256Scalar) (n : Nat) (log : RepresentativeSigningLog) :
    closed secret (TargetRepresentative.query (.inl (.inl n))) log =
      (fun coin => (coin, log)) <$> (TargetPort.query (.inl n) : OracleComp TargetPort _) := rfl

private theorem closed_target (secret : P256Scalar) (key : TargetKey) (log : RepresentativeSigningLog) :
    closed secret (TargetRepresentative.query (.inl (.inr key))) log =
      (fun answer => (answer, log)) <$> (TargetPort.query (.inr key) : OracleComp TargetPort _) := rfl

private theorem closed_sign (secret representative : P256Scalar) (log : RepresentativeSigningLog) :
    closed secret (TargetRepresentative.query (.inr representative)) log =
      (fun reply => (reply, (Signing.advanceLog (0, log) representative reply).2)) <$>
        liftComp (Signing.randomizedSign p256XModOrder p256Generator secret representative) TargetPort := by
  rw [closed, simulateQ_spec_query]
  rw [map_eq_bind_pure_comp]
  rfl

private theorem fixedEndpoint_bind {A B : Type} (targets : TargetKey → Word48) (secret : P256Scalar)
    (P : OracleComp TargetRepresentative A) (next : A → OracleComp TargetRepresentative B)
    (log : RepresentativeSigningLog) :
    runRepresentativeEndpoint targets secret (P >>= next) log =
      runRepresentativeEndpoint targets secret P log >>= fun z =>
        runRepresentativeEndpoint targets secret (next z.1) z.2 := by
  simp only [runRepresentativeEndpoint, simulateQ_bind, StateT.run_bind]

private theorem close_then_fix {A : Type} (targets : TargetKey → Word48) (secret : P256Scalar)
    (P : OracleComp TargetRepresentative A) (log : RepresentativeSigningLog) :
    simulateQ (Signing.Table.fixed targets) (closed secret P log) = runRepresentativeEndpoint targets secret P log := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => rfl
  | query_bind t next ih =>
      rw [closed_bind, simulateQ_bind, fixedEndpoint_bind]
      refine Eq.trans (bind_congr (fun z => ih z.1 z.2)) ?_
      congr 1
      rcases t with (n | key) | representative
      · rw [closed_coin, runRepresentativeEndpoint, simulateQ_map, simulateQ_spec_query,
          simulateQ_spec_query, resolveRepresentativeTargets, simulateQ_spec_query]
        exact (Signing.signingCoins_run p256XModOrder p256Generator id secret n log).symm
      · rw [closed_target, runRepresentativeEndpoint, simulateQ_map, simulateQ_spec_query,
          simulateQ_spec_query, resolveRepresentativeTargets]
        rfl
      · rw [closed_sign, runRepresentativeEndpoint, simulateQ_map, fixedTarget_coins,
          simulateQ_spec_query, resolveRepresentativeTargets, simulateQ_spec_query]
        exact (Signing.signingRequest_run p256XModOrder p256Generator id secret representative log).symm

private noncomputable def lazyEndpoint {A : Type} (secret : P256Scalar) (P : OracleComp TargetRepresentative A)
    (log : RepresentativeSigningLog) (table : TargetCache) : ProbComp (A × RepresentativeSigningLog) :=
  (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret) (lazyResolve P table)).run log

private theorem lazyEndpoint_query_bind {A : Type} (secret : P256Scalar) (t : TargetRepresentative.Domain)
    (next : TargetRepresentative.Range t → OracleComp TargetRepresentative A) (log : RepresentativeSigningLog)
    (table : TargetCache) :
    lazyEndpoint secret (TargetRepresentative.query t >>= next) log table =
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
        ((targetResolver t).run table)).run log >>= fun z =>
          lazyEndpoint secret (next z.1.1) z.2 z.1.2 := by
  simp only [lazyEndpoint, lazyResolve_query_bind, simulateQ_bind, StateT.run_bind]

private theorem lazyTable_query_bind {A : Type} (t : TargetPort.Domain)
    (next : TargetPort.Range t → OracleComp TargetPort A) (table : TargetCache) :
    Signing.Table.run (fun _ => $ᵗ Word48) ((TargetPort.query t : OracleComp TargetPort _) >>= next) table =
      (Signing.Table.impl (fun _ => $ᵗ Word48) t).run table >>= fun z =>
        Signing.Table.run (fun _ => $ᵗ Word48) (next z.1) z.2 := by
  simp only [Signing.Table.run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]

private theorem lazyCoin_step (secret : P256Scalar) (n : Nat) (log : RepresentativeSigningLog)
    (table : TargetCache) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      ((targetResolver (.inl (.inl n))).run table)).run log =
      (fun coin => ((coin, table), log)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  change (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
    ((fun coin => (coin, table)) <$> (RepresentativeSigning.query (.inl n) : OracleComp RepresentativeSigning _))).run log = _
  rw [simulateQ_map, StateT.run_map, simulateQ_spec_query, Signing.signingCoins_run, Functor.map_map]

private theorem lazySign_step (secret representative : P256Scalar) (log : RepresentativeSigningLog)
    (table : TargetCache) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      ((targetResolver (.inr representative)).run table)).run log =
      (fun reply => ((reply, table), (Signing.advanceLog (0, log) representative reply).2)) <$>
        (Signing.randomizedSign p256XModOrder p256Generator secret representative : ProbComp _) := by
  change (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
    ((fun reply => (reply, table)) <$>
      (RepresentativeSigning.query (.inr representative) : OracleComp RepresentativeSigning _))).run log = _
  rw [simulateQ_map, StateT.run_map, simulateQ_spec_query, Signing.signingRequest_run, Functor.map_map]
  rfl

private theorem close_then_lazy {A : Type} (secret : P256Scalar) (P : OracleComp TargetRepresentative A)
    (log : RepresentativeSigningLog) (table : TargetCache) :
    Signing.Table.run (fun _ => $ᵗ Word48) (closed secret P log) table = lazyEndpoint secret P log table := by
  induction P using OracleComp.inductionOn generalizing log table with
  | pure _ => rfl
  | query_bind t next ih =>
      rw [closed_bind, lazyEndpoint_query_bind]
      rcases t with (n | key) | representative
      · rw [closed_coin, bind_map_left, lazyTable_query_bind]
        simp only [Signing.Table.impl, StateT.run_lift, lazyCoin_step, bind_map_left, bind_assoc, pure_bind]
        exact bind_congr fun coin => ih coin log table
      · rw [closed_target, bind_map_left, lazyTable_query_bind]
        cases cached : table key with
        | none =>
          simp only [targetResolver, Signing.Table.impl, StateT.run, cached, simulateQ_map, bind_map_left]
          exact bind_congr fun value => ih value log (Function.update table key (some value))
        | some value =>
          simp only [targetResolver, Signing.Table.impl, StateT.run, cached, simulateQ_pure, pure_bind]
          exact ih value log table
      · rw [closed_sign, bind_map_left, lazyTarget_coins, lazySign_step, bind_map_left]
        exact bind_congr fun reply => ih reply (Signing.advanceLog (0, log) representative reply).2 table

private def chosenRepresentative (out : RepresentativeLateResult) : P256Scalar × Signing.Signature P256Scalar :=
  (out.candidate.map Prod.snd).getD (0, (0, 0))

private noncomputable def targetLateCandidate (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (table : Cache) (Q : P256Point) :
    OracleComp TargetRepresentative (P256Scalar × Signing.Signature P256Scalar) :=
  chosenRepresentative <$> externalRepresentativeLate shake client fallback Q table

/-- This resolver privately draws uniform words on first use and retains
each word for repeated queries. Signing stays on the representative port. -/
noncomputable def lazyRepresentativeAdversary (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (table : Cache) (Q : P256Point) :
    OracleComp RepresentativeSigning (P256Scalar × Signing.Signature P256Scalar) :=
  lazyResolve (targetLateCandidate shake client fallback table Q) (fun _ => none)

private theorem resolver_signBudget {A : Type} (P : OracleComp TargetRepresentative A) (q : Nat)
    (h : IsQueryBoundP P (fun t => t.isRight = true) q) (table : TargetCache) :
    IsQueryBoundP (lazyResolve P table) (fun t => t.isRight = true) q := by
  rw [lazyResolve, isQueryBoundP_map_iff]
  apply IsQueryBoundP.simulateQ_run_StateT_of_step h
  intro t cache
  rcases t with (n | key) | representative
  · simp only [targetResolver, StateT.run_lift]
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun _ _ => isQueryBoundP_pure _ _ _)
  · cases hCache : cache key with
    | none =>
        simp only [targetResolver, StateT.run, hCache, isQueryBoundP_map_iff]
        rw [OracleComp.liftComp_eq_liftM]
        exact isQueryBoundP_liftM_isRight ($ᵗ Word48)
    | some value =>
        simp only [targetResolver, StateT.run, hCache]
        exact isQueryBoundP_pure _ _ _
  · simp only [targetResolver, StateT.run_lift]
    exact isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ _)

/-- The on-demand target draws are private coins. Only the original and
replay physical signing requests can spend the representative signing cap. -/
theorem lazyRepresentativeAdversary_signBudget (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (table : Cache) (Q : P256Point) (qOriginal qReplays : Nat)
    (hOriginal : IsQueryBoundP (client.original Q) (fun t => physicalSignCost t = true) qOriginal)
    (hReplays : ∀ st, IsQueryBoundP (client.replays Q st) (fun t => physicalSignCost t = true) qReplays) :
    IsQueryBoundP (lazyRepresentativeAdversary shake client fallback table Q)
      (fun t => t.isRight = true) (qOriginal + qReplays) := by
  apply resolver_signBudget
  rw [targetLateCandidate, isQueryBoundP_map_iff]
  exact externalRepresentativeLate_signBudget shake client fallback Q table qOriginal qReplays hOriginal hReplays

private theorem runPresampledCandidate (keys : List TargetKey) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray) (table : Cache) (Q : P256Point) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (presampledRepresentativeAdversary keys shake client fallback table Q)).run [] =
      Signing.Table.prefill (fun _ => $ᵗ Word48) keys (fun _ => none) >>= fun sampled =>
        runRepresentativeEndpoint (fun key => (sampled key).getD default) secret
          (targetLateCandidate shake client fallback table Q) [] := by
  simp only [presampledRepresentativeAdversary, simulateQ_bind, StateT.run_bind,
    simulateSigning_coins, bind_map_left, runRepresentativeEndpoint, targetLateCandidate,
    fixedTargetRepresentativeAdversary, simulateQ_map]
  rfl

private theorem lazy_endpoint_law {A : Type} (keys : List TargetKey) (secret : P256Scalar)
    (P : OracleComp TargetRepresentative A) (log : RepresentativeSigningLog)
    (covered : IsQueryBoundP (closed secret P log) (fun t => Signing.Table.outside keys t = true) 0) :
    (Signing.Table.prefill (fun _ => $ᵗ Word48) keys (fun _ => none) >>= fun sampled =>
      runRepresentativeEndpoint (fun key => (sampled key).getD default) secret P log) =ᵈ
      lazyEndpoint secret P log (fun _ => none) := by
  have equivalent := Signing.Table.fixedTable (fun _ => $ᵗ Word48) (closed secret P log) keys default covered
  rw [← close_then_lazy]
  simpa only [close_then_fix] using equivalent

private theorem lazy_presampled_score (keys : List TargetKey) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray) (table : Cache) (Q : P256Point)
    (covered : IsQueryBoundP (closed secret (targetLateCandidate shake client fallback table Q) [])
      (fun t => Signing.Table.outside keys t = true) 0) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (presampledRepresentativeAdversary keys shake client fallback table Q)).run [] =ᵈ
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
        (lazyRepresentativeAdversary shake client fallback table Q)).run [] := by
  rw [runPresampledCandidate]
  exact lazy_endpoint_law keys secret (targetLateCandidate shake client fallback table Q) [] covered

/-- Retain the SHA table and the chronology as well as the candidate when
running the representative experiment with on-demand targets. -/
noncomputable def runLazyRepresentativeLate (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) (Q : P256Point) :
    ProbComp (RepresentativeLateResult × RepresentativeSigningLog) :=
  lazyEndpoint secret (externalRepresentativeLate shake client fallback Q table) [] (fun _ => none)

/-- A successful on-demand run obtains every logged representative and its
final candidate representative from the corresponding byte message's held
digest. The audit's chronological representative log is the actual signer's
log. All digest statements refer to the branch's same final raw table. -/
theorem lazyRepresentativeLate_sha_coverage (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) (Q : P256Point)
    (z : RepresentativeLateResult × RepresentativeSigningLog)
    (hit : z ∈ support (runLazyRepresentativeLate secret shake client fallback table Q))
    (message : ByteArray) (representative : P256Scalar) (signature : Signing.Signature P256Scalar)
    (candidate : z.1.candidate = some (message, representative, signature)) :
    z.2 = representativeLog z.1.fullTrace ∧ z.1.originalTrace.Covered z.1.rawTable ∧
      z.1.fullTrace.Covered z.1.rawTable ∧
      ∃ word, z.1.rawTable message = some word ∧ representative = InnerDigestSigning.p256Representative word := by
  let endpoint := externalRepresentativeLate shake client fallback Q table
  obtain ⟨keys, covers⟩ := Signing.Table.finiteKeys (closed secret endpoint [])
  have law := support_eq_of_evalDistEq (lazy_endpoint_law keys secret endpoint [] covers)
  change z ∈ support (lazyEndpoint secret endpoint [] (fun _ => none)) at hit
  rw [← law, mem_support_bind_iff] at hit
  obtain ⟨targets, _, hit⟩ := hit
  exact ⟨externalRepresentativeLate_log _ secret shake client fallback Q table z hit,
    externalRepresentativeLate_sha_coverage _ secret shake client fallback Q table z hit message representative
      signature candidate⟩

private theorem endpointAuditCover {A B : Type} (secret : P256Scalar)
    (endpoint : OracleComp TargetRepresentative A) (audit : OracleComp TargetPort B) :
    ∃ keys : List TargetKey, IsQueryBoundP (closed secret endpoint [])
        (fun t => Signing.Table.outside keys t = true) 0 ∧
      IsQueryBoundP audit (fun t => Signing.Table.outside keys t = true) 0 := by
  obtain ⟨endpointKeys, hend⟩ := Signing.Table.finiteKeys (closed secret endpoint [])
  obtain ⟨auditKeys, haudit⟩ := Signing.Table.finiteKeys audit
  exact ⟨endpointKeys ++ auditKeys,
    outsideCover_mono (closed secret endpoint []) (fun _ hk => List.mem_append_left _ hk) hend,
    outsideCover_mono audit (fun _ hk => List.mem_append_right _ hk) haudit⟩

/-- In the actual on-demand representative experiment, a successful
candidate can alias a different logged signing message only with the ordinary
full-run SHA birthday probability plus one target programming loss. -/
theorem lazyRepresentativeLate_alias_le (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (qOriginal qReplays : Nat)
    (hOriginal : PFunctor.FreeM.IsChargeBound
      (client.original (secret • p256Generator)) clientShaCharge qOriginal)
    (hReplays : ∀ state, PFunctor.FreeM.IsChargeBound
      (client.replays (secret • p256Generator) state) clientShaCharge qReplays) :
    let Q := secret • p256Generator
    let q := qOriginal + qReplays + 1
    Pr{let z ← runLazyRepresentativeLate secret shake client fallback (fun _ => none) Q}[
      representativeLateAlias z.1] ≤
        ((q * (q - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (q : ℝ≥0∞) * stageLoss (4 * q) 0 := by
  intro Q q
  let endpoint := externalRepresentativeLate shake client fallback Q (fun _ => none)
  let audit := targetClient readAuthenticationB0 (auditedLateRaw secret shake client fallback Q) (fun _ => none)
  obtain ⟨keys, endpointCover, auditCover⟩ := endpointAuditCover secret endpoint audit
  have equivalent : averagedRepresentativeLate keys secret shake client fallback Q (fun _ => none) =ᵈ
      runLazyRepresentativeLate secret shake client fallback (fun _ => none) Q :=
    lazy_endpoint_law keys secret endpoint [] endpointCover
  rw [← equivalent.prEvent_eq]
  exact averagedRepresentativeLate_alias_le keys secret shake client fallback Q q
    (auditedLateRaw_sha_budget secret shake client fallback qOriginal qReplays hOriginal hReplays) auditCover

/-- Bound the actual ordinary one-SHA late original score by the specified
identity-hash representative signing experiment, with XMD targets sampled
on demand. The representative signer receives no byte messages. The alias
term uses the complete ordinary run, including replay signings and the
final candidate digest. -/
theorem lateProgram_original_le_lazyIdentityRepresentative
    (secret : P256Scalar) (hSecret : secret ≠ 0) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (qOriginal qReplays qReplaySign : Nat)
    (hOriginal : PFunctor.FreeM.IsChargeBound
      (client.original (secret • p256Generator)) clientShaCharge qOriginal)
    (hReplays : ∀ state, PFunctor.FreeM.IsChargeBound
      (client.replays (secret • p256Generator) state) clientShaCharge qReplays)
    (hSigns : ∀ state, IsQueryBoundP (client.replays (secret • p256Generator) state)
      (fun t => physicalSignCost t = true) qReplaySign) :
    let Q := secret • p256Generator
    let q := qOriginal + qReplays + 1
    let trial := Signing.Table.run (fun _ => $ᵗ BindingDigest) (lateProgram secret shake client fallback) (fun _ => none)
    let strong := (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (lazyRepresentativeAdversary shake client fallback (fun _ => none) Q)).run []
    Pr{let z ← trial}[observedOriginalWin secret z] ≤
      Pr{let z ← strong}[Signing.StrongWin p256XModOrder p256Generator Q id z.2 z.1.1 z.1.2] +
        ((q * (q - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        2 * ((q : ℝ≥0∞) * stageLoss (4 * q) 0) + qReplaySign * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  intro Q q trial strong
  let endpoint := targetLateCandidate shake client fallback (fun _ => none) Q
  let audited := targetClient readAuthenticationB0 (auditedLateRaw secret shake client fallback Q) (fun _ => none)
  obtain ⟨keys, endpointCover, auditCover⟩ := endpointAuditCover secret endpoint audited
  have exactScore := (lazy_presampled_score keys secret shake client fallback (fun _ => none) Q endpointCover).prEvent_eq
    (fun z => Signing.StrongWin p256XModOrder p256Generator Q id z.2 z.1.1 z.1.2)
  change _ ≤ Pr{let z ← (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (lazyRepresentativeAdversary shake client fallback (fun _ => none) Q)).run []}[_] + _ + _ + _
  rw [← exactScore]
  exact lateProgram_original_le_identityRepresentative keys secret hSecret shake client fallback qOriginal qReplays
    qReplaySign hOriginal hReplays hSigns auditCover

end DeviceBinding.SharedShaReplay

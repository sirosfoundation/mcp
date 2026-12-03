-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayExternal
import DeviceBinding.SharedShaTargetOracle

/-! # Candidate reduction to explicitly representative-level signing

The endpoint signs a supplied P-256 representative. The client obtains that
representative from its coherent raw SHA simulator and keeps the original
message bytes for the device freshness test.
-/

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd ENNReal

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

abbrev RepresentativeSigning := Signing.SigningSpec P256Scalar P256Scalar
abbrev TargetRepresentative := TargetPort + (P256Scalar →ₒ Option (Signing.Signature P256Scalar))

structure RepresentativeLogEntry where
  message : ByteArray
  representative : P256Scalar
  signature : Signing.Signature P256Scalar

abbrev RepresentativeTrace := List RepresentativeLogEntry

def messageLog (trace : RepresentativeTrace) : SigningLog :=
  trace.map fun entry => (entry.message, entry.signature)

def representativeLog (trace : RepresentativeTrace) : Signing.Log P256Scalar P256Scalar :=
  trace.map fun entry => (entry.representative, entry.signature)

def recordRepresentative (trace : RepresentativeTrace) (message : ByteArray) (representative : P256Scalar)
    (reply : Option (Signing.Signature P256Scalar)) : RepresentativeTrace :=
  match reply with
  | none => trace
  | some signature => trace ++ [⟨message, representative, signature⟩]

@[simp] theorem recorded_messageLog (trace : RepresentativeTrace) (message : ByteArray)
    (representative : P256Scalar) (reply : Option (Signing.Signature P256Scalar)) :
    messageLog (recordRepresentative trace message representative reply) =
      (Signing.advanceLog (0, messageLog trace) message reply).2 := by
  cases reply <;> simp [recordRepresentative, messageLog, Signing.advanceLog]

@[simp] theorem recorded_representativeLog (trace : RepresentativeTrace) (message : ByteArray)
    (representative : P256Scalar) (reply : Option (Signing.Signature P256Scalar)) :
    representativeLog (recordRepresentative trace message representative reply) =
      (Signing.advanceLog (0, representativeLog trace) representative reply).2 := by
  cases reply <;> simp [recordRepresentative, representativeLog, Signing.advanceLog]

private def liftTargetRepresentative {A : Type} (P : OracleComp TargetPort A) : OracleComp TargetRepresentative A :=
  Signing.ReplayAuxiliary.embed P

private noncomputable def representativeDigest (classify : B0Classifier) (key : ByteArray) (table : Cache) :
    OracleComp TargetRepresentative (Option BindingDigest × Cache) :=
  liftTargetRepresentative (targetClient classify (raw key) table)

/-- Every message request reads its digest through the same simulator as a
direct raw or XMD query. Only a successful digest lookup issues a request to
the representative endpoint. The audit trace retains both keys at a success. -/
noncomputable def targetRepresentativeClient {A : Type} (classify : B0Classifier)
    (P : OracleComp PublicPhysical A) :
    Cache → RepresentativeTrace → OracleComp TargetRepresentative (Option A × Cache × RepresentativeTrace) :=
  OracleComp.recOn
    (motive := fun _ => Cache → RepresentativeTrace → OracleComp TargetRepresentative
      (Option A × Cache × RepresentativeTrace)) P
    (fun out table trace => pure (some out, table, trace)) fun t _ resume table trace => match t with
      | .inl (.inl n) => do
          let coin ← TargetRepresentative.query (.inl (.inl n))
          resume coin table trace
      | .inl (.inr message) => do
          let (value, table) ← representativeDigest classify message table
          match value with
          | none => pure (none, table, trace)
          | some digest =>
              let representative := InnerDigestSigning.p256Representative digest
              let reply ← TargetRepresentative.query (.inr representative)
              resume reply table (recordRepresentative trace message representative reply)
      | .inr key => do
          let (value, table) ← representativeDigest classify key table
          match value with
          | none => pure (none, table, trace)
          | some digest => resume digest table trace

theorem targetRepresentativeClient_sign {A : Type}
    (classify : B0Classifier) (message : ByteArray)
    (next : Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A)
    (table : Cache) (trace : RepresentativeTrace) :
    targetRepresentativeClient classify (PublicPhysical.query (.inl (.inr message)) >>= next) table trace =
      (do
        let (value, table) ← representativeDigest classify message table
        match value with
        | none => pure (none, table, trace)
        | some digest =>
            let representative := InnerDigestSigning.p256Representative digest
            let reply ← TargetRepresentative.query (.inr representative)
            targetRepresentativeClient classify (next reply) table
              (recordRepresentative trace message representative reply)) := rfl

structure RepresentativeLateResult where
  candidate : Option (ByteArray × P256Scalar × Signing.Signature P256Scalar)
  originalTrace : RepresentativeTrace
  fullTrace : RepresentativeTrace
  rawTable : Cache

/-- Lower the actual original and replay callbacks through one representative
endpoint. The first log snapshot precedes replay and the final candidate is
scored using a fresh read of its digest through the same simulator. -/
noncomputable def externalRepresentativeLate (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (Q : P256Point) (table : Cache) :
    OracleComp TargetRepresentative RepresentativeLateResult := do
  let (first, table, originalTrace) ← targetRepresentativeClient readAuthenticationB0
    (lowerExternal shake (client.original Q)) table []
  match first with
  | none => pure ⟨none, originalTrace, originalTrace, table⟩
  | some (target, state) =>
    let (replay, table, fullTrace) ← targetRepresentativeClient readAuthenticationB0
      (lowerExternal shake (client.replays Q state)) table originalTrace
    match replay with
    | none => pure ⟨none, originalTrace, fullTrace, table⟩
    | some signature =>
      let candidate := Signing.lateSignatureOutput fallback target signature
      let (value, table) ← representativeDigest readAuthenticationB0 candidate.1 table
      pure ⟨value.map (fun d => (candidate.1, InnerDigestSigning.p256Representative d, candidate.2)),
        originalTrace, fullTrace, table⟩

private theorem representativeDigest_signFree (classify : B0Classifier) (key : ByteArray) (table : Cache) :
    IsQueryBoundP (representativeDigest classify key table) (fun t => t.isRight = true) 0 := by
  unfold representativeDigest liftTargetRepresentative Signing.ReplayAuxiliary.embed
  apply isQueryBoundP_simulateQ_zero
  intro t
  exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)

private theorem targetRepresentativeClient_signBudget {A : Type} (classify : B0Classifier)
    (P : OracleComp PublicPhysical A) (table : Cache) (trace : RepresentativeTrace) (q : Nat)
    (h : IsQueryBoundP P (fun t => publicPhysicalSignCost t = true) q) :
    IsQueryBoundP (targetRepresentativeClient classify P table trace) (fun t => t.isRight = true) q := by
  induction P using OracleComp.inductionOn generalizing table trace q with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind t next ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rcases t with (n | message) | key
      · change IsQueryBoundP ((TargetRepresentative.query (.inl (.inl n)) : OracleComp TargetRepresentative _) >>=
          fun coin => targetRepresentativeClient classify (next coin) table trace) _ _
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun coin => ih coin table trace q (h.2 coin)⟩
      · rw [targetRepresentativeClient_sign, ← Nat.zero_add q]
        refine isQueryBoundP_bind (n := 0) (m := q) (representativeDigest_signFree classify message table)
          (fun z _ => ?_)
        rcases z with ⟨(_ | digest), nextTable⟩
        · exact isQueryBoundP_pure _ _ _
        · rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inr (h.1.resolve_left (by simp [publicPhysicalSignCost])), fun reply =>
            ih reply nextTable _ (q - 1) (h.2 reply)⟩
      · change IsQueryBoundP (do
          let (value, table) ← representativeDigest classify key table
          match value with
          | none => pure (none, table, trace)
          | some digest => targetRepresentativeClient classify (next digest) table trace) _ _
        rw [← Nat.zero_add q]
        refine isQueryBoundP_bind (n := 0) (m := q) (representativeDigest_signFree classify key table) (fun z _ => ?_)
        rcases z with ⟨(_ | digest), nextTable⟩
        · exact isQueryBoundP_pure _ _ _
        · exact ih digest nextTable trace q (h.2 digest)

/-- Each original or replay physical signing request issues at most one
representative signing request. The final candidate digest is unsigned. -/
theorem externalRepresentativeLate_signBudget (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (Q : P256Point) (table : Cache) (qOriginal qReplays : Nat)
    (hOriginal : IsQueryBoundP (client.original Q) (fun t => physicalSignCost t = true) qOriginal)
    (hReplays : ∀ st, IsQueryBoundP (client.replays Q st) (fun t => physicalSignCost t = true) qReplays) :
    IsQueryBoundP (externalRepresentativeLate shake client fallback Q table)
      (fun t => t.isRight = true) (qOriginal + qReplays) := by
  unfold externalRepresentativeLate
  refine isQueryBoundP_bind (targetRepresentativeClient_signBudget _ _ _ _ _
    (lowerExternal_signBudget shake _ qOriginal hOriginal)) (fun original _ => ?_)
  rcases original with ⟨(_ | result), table, originalTrace⟩
  · exact isQueryBoundP_pure _ _ _
  obtain ⟨target, state⟩ := result
  rw [← Nat.add_zero qReplays]
  refine isQueryBoundP_bind (m := 0) (targetRepresentativeClient_signBudget _ _ _ _ _
    (lowerExternal_signBudget shake _ qReplays (hReplays state))) (fun replay _ => ?_)
  rcases replay with ⟨(_ | signature), table, fullTrace⟩
  · exact isQueryBoundP_pure _ _ _
  exact isQueryBoundP_bind (n := 0) (m := 0) (representativeDigest_signFree _ _ _)
    (fun _ _ => isQueryBoundP_pure _ _ _)

def resolveRepresentativeTargets (targets : TargetKey → Word48) :
    QueryImpl TargetRepresentative (OracleComp RepresentativeSigning)
  | .inl (.inl n) => RepresentativeSigning.query (.inl n)
  | .inl (.inr key) => pure (targets key)
  | .inr representative => RepresentativeSigning.query (.inr representative)

/-- Give the external simulator a fixed target function and the standard
representative signer. The signer's log is separate from the audit trace. -/
noncomputable def runRepresentativeEndpoint {A : Type} (targets : TargetKey → Word48)
    (secret : P256Scalar) (P : OracleComp TargetRepresentative A)
    (log : Signing.Log P256Scalar P256Scalar) : ProbComp (A × Signing.Log P256Scalar P256Scalar) :=
  (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
    (simulateQ (resolveRepresentativeTargets targets) P)).run log

private theorem runEndpoint_bind {A B : Type} (targets : TargetKey → Word48) (secret : P256Scalar)
    (P : OracleComp TargetRepresentative A) (next : A → OracleComp TargetRepresentative B)
    (log : Signing.Log P256Scalar P256Scalar) :
    runRepresentativeEndpoint targets secret (P >>= next) log =
      runRepresentativeEndpoint targets secret P log >>= fun z =>
        runRepresentativeEndpoint targets secret (next z.1) z.2 := by
  simp only [runRepresentativeEndpoint, simulateQ_bind, StateT.run_bind]

private theorem runEndpoint_pure {A : Type} (targets : TargetKey → Word48) (secret : P256Scalar)
    (out : A) (log : Signing.Log P256Scalar P256Scalar) :
    runRepresentativeEndpoint targets secret (pure out) log = pure (out, log) := rfl

private theorem runEndpoint_coin (targets : TargetKey → Word48) (secret : P256Scalar)
    (n : Nat) (log : Signing.Log P256Scalar P256Scalar) :
    runRepresentativeEndpoint targets secret (TargetRepresentative.query (.inl (.inl n))) log =
      (fun coin => (coin, log)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp only [runRepresentativeEndpoint, simulateQ_spec_query, resolveRepresentativeTargets]
  exact Signing.signingCoins_run p256XModOrder p256Generator id secret n log

private theorem runEndpoint_target (targets : TargetKey → Word48) (secret : P256Scalar)
    (key : TargetKey) (log : Signing.Log P256Scalar P256Scalar) :
    runRepresentativeEndpoint targets secret (TargetRepresentative.query (.inl (.inr key))) log =
      pure (targets key, log) := rfl

private theorem runEndpoint_sign (targets : TargetKey → Word48) (secret representative : P256Scalar)
    (log : Signing.Log P256Scalar P256Scalar) :
    runRepresentativeEndpoint targets secret (TargetRepresentative.query (.inr representative)) log =
      (fun reply => (reply, (Signing.advanceLog (0, log) representative reply).2)) <$>
        Signing.randomizedSign p256XModOrder p256Generator secret representative := by
  simp only [runRepresentativeEndpoint, simulateQ_spec_query, resolveRepresentativeTargets]
  exact Signing.signingRequest_run p256XModOrder p256Generator id secret representative log

private theorem runEndpoint_liftTarget {A : Type} (targets : TargetKey → Word48) (secret : P256Scalar)
    (P : OracleComp TargetPort A) (log : Signing.Log P256Scalar P256Scalar) :
    runRepresentativeEndpoint targets secret (liftTargetRepresentative P) log =
      (fun out => (out, log)) <$> simulateQ (Signing.Table.fixed targets) P := by
  induction P using OracleComp.inductionOn with
  | pure out => simp [liftTargetRepresentative, Signing.ReplayAuxiliary.embed, runEndpoint_pure]
  | query_bind t next ih =>
      simp only [liftTargetRepresentative, Signing.ReplayAuxiliary.embed, simulateQ_bind,
        simulateQ_spec_query] at ih ⊢
      rw [runEndpoint_bind]
      cases t with
      | inl n =>
          rw [runEndpoint_coin targets secret n log]
          simp only [Signing.Table.fixed, bind_map_left, map_bind]
          exact bind_congr ih
      | inr key =>
          rw [runEndpoint_target targets secret key log]
          simp only [Signing.Table.fixed, pure_bind]
          exact ih (targets key)

private theorem runEndpoint_digest_log (classify : B0Classifier) (targets : TargetKey → Word48)
    (secret : P256Scalar) (key : ByteArray) (table : Cache) (log : Signing.Log P256Scalar P256Scalar)
    (z : (Option BindingDigest × Cache) × Signing.Log P256Scalar P256Scalar)
    (hz : z ∈ support (runRepresentativeEndpoint targets secret (representativeDigest classify key table) log)) :
    z.2 = log := by
  rw [representativeDigest, runEndpoint_liftTarget, support_map] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

def RepresentativeTrace.Covered (trace : RepresentativeTrace) (table : Cache) : Prop :=
  ∀ entry ∈ trace, ∃ word, table entry.message = some word ∧
    entry.representative = InnerDigestSigning.p256Representative word

private theorem traceCovered_extends {trace : RepresentativeTrace} {table next : Cache}
    (covered : trace.Covered table) (grows : Extends table next) : trace.Covered next := by
  intro entry found
  obtain ⟨word, cell, equal⟩ := covered entry found
  exact ⟨word, grows _ _ cell, equal⟩

private theorem traceCovered_record {trace : RepresentativeTrace} {table : Cache}
    (covered : trace.Covered table) (message : ByteArray) (word : BindingDigest)
    (held : table message = some word) (reply : Option (Signing.Signature P256Scalar)) :
    (recordRepresentative trace message (InnerDigestSigning.p256Representative word) reply).Covered table := by
  cases reply with
  | none => exact covered
  | some signature =>
      intro entry found
      simp only [recordRepresentative, List.mem_append, List.mem_singleton] at found
      rcases found with old | rfl
      · exact covered entry old
      · exact ⟨word, held, rfl⟩

private theorem runEndpoint_digest_cell (classify : B0Classifier) (targets : TargetKey → Word48)
    (secret : P256Scalar) (key : ByteArray) (table table' : Cache) (word : BindingDigest)
    (log log' : Signing.Log P256Scalar P256Scalar)
    (hit : ((some word, table'), log') ∈ support (runRepresentativeEndpoint targets secret
      (representativeDigest classify key table) log)) : Extends table table' ∧ table' key = some word := by
  rw [representativeDigest, runEndpoint_liftTarget, support_map] at hit
  obtain ⟨answer, answered, eq⟩ := hit
  have hitAnswer : answer = (some word, table') := congrArg Prod.fst eq
  subst answer
  exact targetClient_read_cell classify targets key table word table' answered

private theorem targetRepresentativeClient_covered {A : Type} (classify : B0Classifier)
    (targets : TargetKey → Word48) (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (table : Cache) (trace : RepresentativeTrace) (covered : trace.Covered table)
    (log : Signing.Log P256Scalar P256Scalar)
    (z : (Option A × Cache × RepresentativeTrace) × Signing.Log P256Scalar P256Scalar)
    (hit : z ∈ support (runRepresentativeEndpoint targets secret (targetRepresentativeClient classify P table trace) log))
    (accepted : z.1.1 ≠ none) : Extends table z.1.2.1 ∧ z.1.2.2.Covered z.1.2.1 := by
  induction P using OracleComp.inductionOn generalizing table trace log z with
  | pure out =>
      change z ∈ support (runRepresentativeEndpoint targets secret (pure (some out, table, trace)) log) at hit
      rw [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at hit
      subst z
      exact ⟨fun _ _ h => h, covered⟩
  | query_bind t next ih =>
      rcases t with (n | message) | key
      · change z ∈ support (runRepresentativeEndpoint targets secret
          ((TargetRepresentative.query (.inl (.inl n)) : OracleComp TargetRepresentative _) >>= fun coin =>
            targetRepresentativeClient classify (next coin) table trace) log) at hit
        rw [runEndpoint_bind, runEndpoint_coin, bind_map_left, mem_support_bind_iff] at hit
        obtain ⟨coin, _, nextHit⟩ := hit
        exact ih coin table trace covered log z nextHit accepted
      · rw [targetRepresentativeClient_sign, runEndpoint_bind, mem_support_bind_iff] at hit
        obtain ⟨⟨⟨value, nextTable⟩, nextLog⟩, digestHit, nextHit⟩ := hit
        cases value with
        | none =>
            simp only [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at nextHit
            exact (accepted (congrArg (fun x => x.1.1) nextHit)).elim
        | some digest =>
            obtain ⟨grows, held⟩ := runEndpoint_digest_cell _ _ _ _ _ _ _ _ _ digestHit
            simp only [runEndpoint_bind, runEndpoint_sign, bind_map_left, mem_support_bind_iff] at nextHit
            obtain ⟨reply, _, remaining⟩ := nextHit
            have ready := traceCovered_record (traceCovered_extends covered grows) message digest held reply
            obtain ⟨finalGrows, finalCoverage⟩ := ih reply nextTable _ ready _ z remaining accepted
            exact ⟨fun k x h => finalGrows k x (grows k x h), finalCoverage⟩
      · change z ∈ support (runRepresentativeEndpoint targets secret (do
          let (value, table) ← representativeDigest classify key table
          match value with
          | none => pure (none, table, trace)
          | some digest => targetRepresentativeClient classify (next digest) table trace) log) at hit
        rw [runEndpoint_bind, mem_support_bind_iff] at hit
        obtain ⟨⟨⟨value, nextTable⟩, nextLog⟩, digestHit, nextHit⟩ := hit
        cases value with
        | none =>
            simp only [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at nextHit
            exact (accepted (congrArg (fun x => x.1.1) nextHit)).elim
        | some digest =>
            obtain ⟨grows, _⟩ := runEndpoint_digest_cell _ _ _ _ _ _ _ _ _ digestHit
            obtain ⟨finalGrows, finalCoverage⟩ := ih digest nextTable trace (traceCovered_extends covered grows)
              nextLog z nextHit accepted
            exact ⟨fun k x h => finalGrows k x (grows k x h), finalCoverage⟩

/-- Every successful entry in the audit corresponds to the same entry in the
standard endpoint log, in the same order. Refusal or abort adds no entry. -/
theorem targetRepresentativeClient_log {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (secret : P256Scalar) (P : OracleComp PublicPhysical A) (table : Cache) (trace : RepresentativeTrace)
    (z : (Option A × Cache × RepresentativeTrace) × Signing.Log P256Scalar P256Scalar)
    (hz : z ∈ support (runRepresentativeEndpoint targets secret
      (targetRepresentativeClient classify P table trace) (representativeLog trace))) :
    z.2 = representativeLog z.1.2.2 := by
  induction P using OracleComp.inductionOn generalizing table trace z with
  | pure out =>
      change z ∈ support (runRepresentativeEndpoint targets secret (pure (some out, table, trace))
        (representativeLog trace)) at hz
      rw [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      rfl
  | query_bind t next ih =>
      rcases t with (n | message) | key
      · change z ∈ support (runRepresentativeEndpoint targets secret
          ((TargetRepresentative.query (.inl (.inl n)) : OracleComp TargetRepresentative _) >>= fun coin =>
            targetRepresentativeClient classify (next coin) table trace) (representativeLog trace)) at hz
        rw [runEndpoint_bind, runEndpoint_coin, bind_map_left, mem_support_bind_iff] at hz
        obtain ⟨coin, _, hz⟩ := hz
        exact ih coin table trace z hz
      · rw [targetRepresentativeClient_sign, runEndpoint_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨⟨value, nextTable⟩, log⟩, hr, hz⟩ := hz
        have he : log = representativeLog trace := runEndpoint_digest_log _ _ _ _ _ _ _ hr
        subst log
        cases value with
        | none =>
            simp only [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at hz
            subst z
            rfl
        | some digest =>
            simp only [runEndpoint_bind, runEndpoint_sign, bind_map_left, mem_support_bind_iff] at hz
            obtain ⟨reply, _, hz⟩ := hz
            rw [← recorded_representativeLog trace message] at hz
            exact ih reply nextTable _ z hz
      · change z ∈ support (runRepresentativeEndpoint targets secret (do
          let (value, table) ← representativeDigest classify key table
          match value with
          | none => pure (none, table, trace)
          | some digest => targetRepresentativeClient classify (next digest) table trace)
          (representativeLog trace)) at hz
        rw [runEndpoint_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨⟨value, nextTable⟩, log⟩, hr, hz⟩ := hz
        have he : log = representativeLog trace := runEndpoint_digest_log _ _ _ _ _ _ _ hr
        subst log
        cases value with
        | none =>
            simp only [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at hz
            subst z
            rfl
        | some digest => exact ih digest nextTable trace z hz

/-- The complete late client appends exactly the representative endpoint's
original and replay responses. The final candidate SHA lookup is sign-free. -/
theorem externalRepresentativeLate_log (targets : TargetKey → Word48) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray) (Q : P256Point)
    (table : Cache) (z : RepresentativeLateResult × Signing.Log P256Scalar P256Scalar)
    (hz : z ∈ support (runRepresentativeEndpoint targets secret
      (externalRepresentativeLate shake client fallback Q table) [])) :
    z.2 = representativeLog z.1.fullTrace := by
  rw [externalRepresentativeLate, runEndpoint_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨first, table, originalTrace⟩, originalLog⟩, hf, hz⟩ := hz
  have ho : originalLog = representativeLog originalTrace :=
    targetRepresentativeClient_log _ _ _ _ _ [] _ hf
  subst originalLog
  cases first with
  | none =>
      simp only [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      rfl
  | some original =>
      obtain ⟨target, state⟩ := original
      simp only [runEndpoint_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨replay, table', fullTrace⟩, fullLog⟩, hr, hz⟩ := hz
      have he : fullLog = representativeLog fullTrace := targetRepresentativeClient_log _ _ _ _ _ _ _ hr
      subst fullLog
      cases replay with
      | none =>
          simp only [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at hz
          subst z
          rfl
      | some signature =>
          simp only [runEndpoint_bind, mem_support_bind_iff] at hz
          obtain ⟨⟨⟨value, finalTable⟩, finalLog⟩, hd, hz⟩ := hz
          have hf : finalLog = representativeLog fullTrace := runEndpoint_digest_log _ _ _ _ _ _ _ hd
          subst finalLog
          simp only [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at hz
          subst z
          rfl

/-- On every successful extraction, both chronological audit snapshots and
the final candidate use the digest words stored at their exact byte addresses
in the simulator's final raw SHA table. This statement holds for every
fixed target function and every initial raw table. -/
theorem externalRepresentativeLate_sha_coverage (targets : TargetKey → Word48) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray) (Q : P256Point) (table : Cache)
    (z : RepresentativeLateResult × Signing.Log P256Scalar P256Scalar)
    (hit : z ∈ support (runRepresentativeEndpoint targets secret (externalRepresentativeLate shake client fallback Q table) []))
    (message : ByteArray) (representative : P256Scalar) (signature : Signing.Signature P256Scalar)
    (candidate : z.1.candidate = some (message, representative, signature)) :
    z.1.originalTrace.Covered z.1.rawTable ∧ z.1.fullTrace.Covered z.1.rawTable ∧
      ∃ word, z.1.rawTable message = some word ∧ representative = InnerDigestSigning.p256Representative word := by
  rw [externalRepresentativeLate, runEndpoint_bind, mem_support_bind_iff] at hit
  obtain ⟨⟨⟨original, table₁, originalTrace⟩, originalLog⟩, originalHit, state⟩ := hit
  cases original with
  | none =>
      simp only [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at state
      subst z
      simp at candidate
  | some original =>
      obtain ⟨target, sourceState⟩ := original
      have initialCovered : RepresentativeTrace.Covered [] table := by simp [RepresentativeTrace.Covered]
      have originalCovered := (targetRepresentativeClient_covered _ _ _ _ _ _ initialCovered _ _ originalHit (by simp)).2
      simp only [runEndpoint_bind, mem_support_bind_iff] at state
      obtain ⟨⟨⟨replay, table₂, fullTrace⟩, allLog⟩, replayHit, final⟩ := state
      cases replay with
      | none =>
          simp only [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at final
          subst z
          simp at candidate
      | some found =>
          obtain ⟨replayGrows, replayCovered⟩ := targetRepresentativeClient_covered _ _ _ _ _ _ originalCovered _ _
            replayHit (by simp)
          simp only [runEndpoint_bind, mem_support_bind_iff] at final
          obtain ⟨⟨⟨value, finalTable⟩, finalLog⟩, digestHit, final⟩ := final
          simp only [runEndpoint_pure, support_pure, Set.mem_singleton_iff] at final
          subst z
          cases value with
          | none => simp at candidate
          | some word =>
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at candidate
              obtain ⟨rfl, rfl, rfl⟩ := candidate
              obtain ⟨finalGrows, held⟩ := runEndpoint_digest_cell _ _ _ _ _ _ _ _ _ digestHit
              exact ⟨traceCovered_extends (traceCovered_extends originalCovered replayGrows) finalGrows,
                traceCovered_extends replayCovered finalGrows, ⟨word, held, rfl⟩⟩

private def representativeCandidate (out : RepresentativeLateResult) :
    P256Scalar × Signing.Signature P256Scalar :=
  (out.candidate.map Prod.snd).getD (0, (0, 0))

/-- The candidate adversary for the identity-hash representative experiment.
It outputs the actual simulator representative and the recovered signature.
The byte-message signing semantics remain a separate experiment. -/
noncomputable def fixedTargetRepresentativeAdversary (targets : TargetKey → Word48) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) (Q : P256Point) :
    OracleComp RepresentativeSigning (P256Scalar × Signing.Signature P256Scalar) :=
  representativeCandidate <$>
    simulateQ (resolveRepresentativeTargets targets) (externalRepresentativeLate shake client fallback Q table)

/-- The distinct-message alias event required to transfer freshness. It only
flags an entry having the same representative and a signature equivalent to
the candidate signature, since other representative matches do not matter
for strong freshness. -/
def RepresentativeAlias (trace : RepresentativeTrace) (message : ByteArray)
    (representative : P256Scalar) (signature : Signing.Signature P256Scalar) : Prop :=
  ∃ entry ∈ trace, entry.message ≠ message ∧
    entry.representative = representative ∧ Signing.UpToSign entry.signature signature

theorem representativeFresh_of_messageFresh (trace : RepresentativeTrace) (message : ByteArray)
    (representative : P256Scalar) (signature : Signing.Signature P256Scalar)
    (fresh : Signing.Fresh (messageLog trace) message signature)
    (noAlias : ¬ RepresentativeAlias trace message representative signature) :
    Signing.Fresh (representativeLog trace) representative signature := by
  rintro ⟨entry, hm, he, hs⟩
  obtain ⟨earlier, hEarlier, rfl⟩ := List.mem_map.mp hm
  by_cases same : earlier.message = message
  · exact fresh ⟨(earlier.message, earlier.signature), List.mem_map.mpr ⟨earlier, hEarlier, rfl⟩, same, hs⟩
  · exact noAlias ⟨earlier, hEarlier, same, he, hs⟩

theorem representativeStrongWin_of_messageWin (Q : P256Point) (trace : RepresentativeTrace)
    (message : ByteArray) (representative : P256Scalar) (signature : Signing.Signature P256Scalar)
    (win : Signing.StrongWin p256XModOrder p256Generator Q (fun _ => representative)
      (messageLog trace) message signature)
    (noAlias : ¬ RepresentativeAlias trace message representative signature) :
    Signing.StrongWin p256XModOrder p256Generator Q id (representativeLog trace) representative signature :=
  ⟨win.1, representativeFresh_of_messageFresh trace message representative signature win.2 noAlias⟩

/-- Byte-level strong scoring on the same extracted representative, prior to
transporting the freshness comparison to the representative oracle. -/
def representativeLateByteWin (Q : P256Point) (out : RepresentativeLateResult) : Prop :=
  ∃ message representative signature, out.candidate = some (message, representative, signature) ∧
    Signing.StrongWin p256XModOrder p256Generator Q (fun _ => representative)
      (messageLog out.fullTrace) message signature

def representativeLateAlias (out : RepresentativeLateResult) : Prop :=
  ∃ message representative signature, out.candidate = some (message, representative, signature) ∧
    RepresentativeAlias out.fullTrace message representative signature

/-- Candidate strong-signing reduction with all forwarded original and replay
calls charged to the representative signer's real log. The additive event
states exactly the message-to-representative freshness loss for the observed
candidate. This experiment's signing endpoint takes representatives. -/
theorem externalRepresentativeLate_messageWin_le_strong_plus_alias
    (targets : TargetKey → Word48) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) :
    let Q := secret • p256Generator
    let run := runRepresentativeEndpoint targets secret
      (externalRepresentativeLate shake client fallback Q table) []
    let strong := (simulateQ (Signing.signingImpl p256XModOrder p256Generator id secret)
      (fixedTargetRepresentativeAdversary targets shake client fallback table Q)).run []
    Pr{let z ← run}[representativeLateByteWin Q z.1] ≤
      Pr{let z ← strong}[Signing.StrongWin p256XModOrder p256Generator Q id z.2 z.1.1 z.1.2] +
        Pr{let z ← run}[representativeLateAlias z.1] := by
  intro Q run strong
  have policy : strong = (fun z => (representativeCandidate z.1, z.2)) <$> run := by
    simp only [strong, run, fixedTargetRepresentativeAdversary, runRepresentativeEndpoint,
      simulateQ_map, StateT.run_map]
  rw [policy, prEvent_map]
  let endpointWin := fun (z : RepresentativeLateResult × Signing.Log P256Scalar P256Scalar) =>
    Signing.StrongWin p256XModOrder p256Generator Q id z.2
      (representativeCandidate z.1).1 (representativeCandidate z.1).2
  have hcover : ∀ z ∈ support run, representativeLateByteWin Q z.1 →
      endpointWin z ∨ representativeLateAlias z.1 := by
    intro z hz hwin
    obtain ⟨msg, representative, signature, candidate, hwin⟩ := hwin
    by_cases hAlias : RepresentativeAlias z.1.fullTrace msg representative signature
    · exact Or.inr ⟨msg, representative, signature, candidate, hAlias⟩
    · have hlog := externalRepresentativeLate_log targets secret shake client fallback Q table z hz
      refine Or.inl ?_
      simpa only [endpointWin, representativeCandidate, candidate, hlog, Option.map_some, Option.getD_some] using
        representativeStrongWin_of_messageWin Q z.1.fullTrace msg representative signature hwin hAlias
  exact (prEvent_mono_of_support run _ _ hcover).trans (prEvent_or_le run _ _)

private noncomputable def auditedRawImpl (secret : P256Scalar) :
    QueryImpl PublicPhysical (StateT RepresentativeTrace (OracleComp Raw))
  | .inl (.inl n) => StateT.lift (Raw.query (.inl n))
  | .inl (.inr message) => fun trace => do
      let digest ← raw message
      let representative := InnerDigestSigning.p256Representative digest
      let reply ← liftComp (Signing.randomizedSign p256XModOrder p256Generator secret representative) Raw
      pure (reply, recordRepresentative trace message representative reply)
  | .inr key => StateT.lift (raw key)

/-- The ordinary raw client with an audit of which representative each
successful original byte-message signing request actually used. -/
noncomputable def auditedRawClient {A : Type} (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (trace : RepresentativeTrace) : OracleComp Raw (A × RepresentativeTrace) :=
  (simulateQ (auditedRawImpl secret) P).run trace

theorem auditedRawClient_bind {A B : Type} (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (next : A → OracleComp PublicPhysical B) (trace : RepresentativeTrace) :
    auditedRawClient secret (P >>= next) trace = auditedRawClient secret P trace >>= fun z =>
      auditedRawClient secret (next z.1) z.2 := by
  simp only [auditedRawClient, simulateQ_bind, StateT.run_bind]

theorem auditedRawClient_coin (secret : P256Scalar) (n : Nat) (trace : RepresentativeTrace) :
    auditedRawClient secret (PublicPhysical.query (.inl (.inl n))) trace =
      (fun coin => (coin, trace)) <$> (Raw.query (.inl n) : OracleComp Raw (Fin (n + 1))) := rfl

theorem auditedRawClient_sha (secret : P256Scalar) (key : ByteArray) (trace : RepresentativeTrace) :
    auditedRawClient secret (PublicPhysical.query (.inr key)) trace =
      (fun digest => (digest, trace)) <$> raw key := rfl

theorem auditedRawClient_sign (secret : P256Scalar) (message : ByteArray) (trace : RepresentativeTrace) :
    auditedRawClient secret (PublicPhysical.query (.inl (.inr message))) trace = (do
      let digest ← raw message
      let representative := InnerDigestSigning.p256Representative digest
      let reply ← liftComp (Signing.randomizedSign p256XModOrder p256Generator secret representative) Raw
      pure (reply, recordRepresentative trace message representative reply) :
      OracleComp Raw (Option (Signing.Signature P256Scalar) × RepresentativeTrace)) := by
  rw [auditedRawClient, simulateQ_spec_query]
  rfl

private theorem externalTarget_coin {A : Type} (classify : B0Classifier)
    (n : Nat) (next : Fin (n + 1) → OracleComp Raw A) (table : Cache) :
    targetClient classify (Raw.query (.inl n) >>= next) table =
      (TargetPort.query (.inl n) : OracleComp TargetPort _) >>= fun a => targetClient classify (next a) table := by
  change (liftComp (directStep (.inl n) table) TargetPort >>= fun z =>
      match z.1 with
      | none => pure (none, z.2)
      | some v => targetClient classify (next v) z.2) = _
  have h : directStep (.inl n) table =
      (fun a => (some a, table)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := rfl
  rw [h, liftComp_map, liftComp_liftM_query, bind_map_left]
  rfl

private theorem externalTarget_coins {A B : Type} (classify : B0Classifier)
    (P : ProbComp A) (next : A → OracleComp Raw B) (table : Cache) :
    targetClient classify (liftComp P Raw >>= next) table =
      liftComp P TargetPort >>= fun a => targetClient classify (next a) table := by
  induction P using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n tail ih =>
      simp only [liftComp_bind, liftComp_liftM_query, bind_assoc]
      change targetClient classify ((Raw.query (.inl n) : OracleComp Raw _) >>= fun a =>
        liftComp (tail a) Raw >>= next) table =
        ((TargetPort.query (.inl n) : OracleComp TargetPort _) >>= fun a =>
          liftComp (tail a) TargetPort >>= fun b => targetClient classify (next b) table)
      rw [externalTarget_coin]
      exact bind_congr ih

private theorem fixedTarget_coins {A : Type} (targets : TargetKey → Word48) (P : ProbComp A) :
    simulateQ (Signing.Table.fixed targets) (liftComp P TargetPort) = P := by
  induction P using OracleComp.inductionOn with
  | pure out => rfl
  | query_bind n next ih =>
      rw [liftComp_bind, liftComp_liftM_query, simulateQ_bind]
      change simulateQ (Signing.Table.fixed targets) (liftM (TargetPort.query (.inl n))) >>= _ = _
      rw [simulateQ_spec_query]
      exact bind_congr ih

private theorem auditedRaw_query {A : Type} (secret : P256Scalar) (t : PublicPhysical.Domain)
    (next : PublicPhysical.Range t → OracleComp PublicPhysical A) (trace : RepresentativeTrace) :
    auditedRawClient secret (PublicPhysical.query t >>= next) trace =
      (auditedRawImpl secret t).run trace >>= fun z => auditedRawClient secret (next z.1) z.2 := by
  simp only [auditedRawClient, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

private def auditedTargetOutput {A : Type}
    (z : (Option A × Cache × RepresentativeTrace) × Signing.Log P256Scalar P256Scalar) :
    Option (A × RepresentativeTrace) × Cache :=
  (z.1.1.map (fun a => (a, z.1.2.2)), z.1.2.1)

/-- At any fixed external target function, interpreting the actual external
representative signer with its honest randomized rule commutes with the XMD
target compiler. Both sides preserve every successful byte and
representative log entry and use the same raw cache. -/
theorem representativeEndpoint_target_fusion {A : Type} (classify : B0Classifier)
    (targets : TargetKey → Word48) (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (table : Cache) (trace : RepresentativeTrace) (log : Signing.Log P256Scalar P256Scalar) :
    auditedTargetOutput <$> runRepresentativeEndpoint targets secret
      (targetRepresentativeClient classify P table trace) log =
    simulateQ (Signing.Table.fixed targets) (targetClient classify (auditedRawClient secret P trace) table) := by
  induction P using OracleComp.inductionOn generalizing table trace log with
  | pure out => rfl
  | query_bind t next ih =>
      rw [auditedRaw_query]
      rcases t with (n | message) | key
      · change auditedTargetOutput <$> runRepresentativeEndpoint targets secret
            ((TargetRepresentative.query (.inl (.inl n)) : OracleComp TargetRepresentative _) >>= fun coin =>
              targetRepresentativeClient classify (next coin) table trace) log = _
        rw [runEndpoint_bind, runEndpoint_coin, bind_map_left, map_bind]
        simp only [auditedRawImpl, StateT.run_lift]
        exact bind_congr fun coin => ih coin table trace log
      · rw [targetRepresentativeClient_sign, runEndpoint_bind, representativeDigest, runEndpoint_liftTarget,
          bind_map_left, map_bind]
        simp only [auditedRawImpl, StateT.run, bind_assoc, pure_bind]
        rw [targetClient_bind, simulateQ_bind]
        refine bind_congr fun z => ?_
        rcases z with ⟨value, nextTable⟩
        cases value with
        | none => rfl
        | some digest =>
            simp only [runEndpoint_bind, runEndpoint_sign, bind_map_left, map_bind,
              externalTarget_coins, simulateQ_bind, fixedTarget_coins]
            exact bind_congr fun reply => ih reply nextTable _ _
      · change auditedTargetOutput <$> runRepresentativeEndpoint targets secret (do
            let (value, table) ← representativeDigest classify key table
            match value with
            | none => pure (none, table, trace)
            | some digest => targetRepresentativeClient classify (next digest) table trace) log =
          simulateQ (Signing.Table.fixed targets)
            (targetClient classify (raw key >>= fun digest => auditedRawClient secret (next digest) trace) table)
        rw [runEndpoint_bind, representativeDigest, runEndpoint_liftTarget, bind_map_left, map_bind,
          targetClient_bind, simulateQ_bind]
        refine bind_congr fun z => ?_
        rcases z with ⟨value, nextTable⟩
        cases value with
        | none => rfl
        | some digest => exact ih digest nextTable trace log

abbrev AuditedLateCandidate := (ByteArray × P256Scalar × Signing.Signature P256Scalar) × RepresentativeTrace

def auditedCandidateAlias (out : AuditedLateCandidate) : Prop :=
  RepresentativeAlias out.2 out.1.1 out.1.2.1 out.1.2.2

def auditedCandidateByteWin (Q : P256Point) (out : AuditedLateCandidate) : Prop :=
  Signing.StrongWin p256XModOrder p256Generator Q (fun _ => out.1.2.1)
    (messageLog out.2) out.1.1 out.1.2.2

private def auditedLateOutput (z : RepresentativeLateResult × Signing.Log P256Scalar P256Scalar) :
    Option AuditedLateCandidate × Cache :=
  (z.1.candidate.map (fun candidate => (candidate, z.1.fullTrace)), z.1.rawTable)

private def rawLateCandidate (candidate : ByteArray × Signing.Signature P256Scalar)
    (trace : RepresentativeTrace) : OracleComp Raw AuditedLateCandidate := do
  let digest ← raw candidate.1
  pure ((candidate.1, InnerDigestSigning.p256Representative digest, candidate.2), trace)

/-- Ordinary shared-SHA execution of the actual original and replay
callbacks with an audit of every successful representative signing request. -/
noncomputable def auditedLateRaw (secret : P256Scalar) (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (Q : P256Point) : OracleComp Raw AuditedLateCandidate := do
  let ((target, state), originalTrace) ← auditedRawClient secret (lowerExternal shake (client.original Q)) []
  let (signature, fullTrace) ← auditedRawClient secret (lowerExternal shake (client.replays Q state)) originalTrace
  rawLateCandidate (Signing.lateSignatureOutput fallback target signature) fullTrace

/-- The complete replay client, including its final digest query, has the
same successful candidate and audit in the fixed-target representative
experiment and the target compilation of ordinary audited raw execution. -/
theorem externalRepresentativeLate_fusion_fixed (targets : TargetKey → Word48) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (Q : P256Point) (table : Cache) :
    auditedLateOutput <$> runRepresentativeEndpoint targets secret
      (externalRepresentativeLate shake client fallback Q table) [] =
    simulateQ (Signing.Table.fixed targets) (targetClient readAuthenticationB0
      (auditedLateRaw secret shake client fallback Q) table) := by
  unfold externalRepresentativeLate auditedLateRaw
  rw [runEndpoint_bind, map_bind, targetClient_bind, simulateQ_bind,
    ← representativeEndpoint_target_fusion readAuthenticationB0 targets secret
      (lowerExternal shake (client.original Q)) table [] [], bind_map_left]
  refine bind_congr fun z => ?_
  rcases z with ⟨⟨value, firstTable, originalTrace⟩, originalLog⟩
  cases value with
  | none => rfl
  | some original =>
      obtain ⟨target, state⟩ := original
      simp only [auditedTargetOutput, Option.map_some, runEndpoint_bind, map_bind]
      rw [targetClient_bind, simulateQ_bind, ← representativeEndpoint_target_fusion readAuthenticationB0 targets secret
        (lowerExternal shake (client.replays Q state)) firstTable originalTrace originalLog, bind_map_left]
      refine bind_congr fun z => ?_
      rcases z with ⟨⟨value, replayTable, fullTrace⟩, fullLog⟩
      cases value with
      | none => rfl
      | some signature =>
          simp only [auditedTargetOutput, Option.map_some, rawLateCandidate]
          rw [runEndpoint_bind, representativeDigest, runEndpoint_liftTarget, bind_map_left, map_bind,
            targetClient_bind, simulateQ_bind]
          refine bind_congr fun z => ?_
          rcases z with ⟨digest, finalTable⟩
          cases digest <;> rfl

/-- Only the candidate and successful audit entries reach the observable
event. The equality does not give the oracle client access to the cache. -/
theorem externalRepresentativeLate_event_fusion_fixed (targets : TargetKey → Word48) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (Q : P256Point) (table : Cache) (event : AuditedLateCandidate → Prop) :
    let physical := runRepresentativeEndpoint targets secret
      (externalRepresentativeLate shake client fallback Q table) []
    let compiled := simulateQ (Signing.Table.fixed targets) (targetClient readAuthenticationB0
      (auditedLateRaw secret shake client fallback Q) table)
    Pr{let z ← physical}[∃ candidate, z.1.candidate = some candidate ∧ event (candidate, z.1.fullTrace)] =
      Pr{let z ← compiled}[∃ out, z.1 = some out ∧ event out] := by
  intro physical compiled
  have law : auditedLateOutput <$> physical = compiled :=
    externalRepresentativeLate_fusion_fixed targets secret shake client fallback Q table
  rw [← law, prEvent_map]
  apply prEvent_congr
  intro z
  cases he : z.1.candidate with
  | none => simp [auditedLateOutput, he]
  | some candidate => simp [auditedLateOutput, he]

end DeviceBinding.SharedShaReplay

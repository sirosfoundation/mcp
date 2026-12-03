-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayExternalTarget

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

abbrev TargetOutcome (A : Type) := (Option A × Cache) × SigningLog

noncomputable def fixedTargetSha (classify : B0Classifier) (targets : TargetKey → Word48)
    (key : ByteArray) (table : Cache) : ProbComp (Option BindingDigest × Cache) :=
  simulateQ (Signing.Table.fixed targets) (targetClient classify (raw key) table)

theorem fixedTargetSha_cached (classify : B0Classifier) (targets : TargetKey → Word48)
    (key : ByteArray) (table : Cache) (digest : BindingDigest)
    (unmarked : classify key = none) (held : table key = some digest) :
    fixedTargetSha classify targets key table = pure (some digest, table) := by
  have hit := targetClient_direct_cached classify key (fun answer => pure answer) table digest unmarked held
  have hp : targetClient classify (pure digest : OracleComp Raw BindingDigest) table = pure (some digest, table) := rfl
  simp only [bind_pure, hp] at hit
  rw [fixedTargetSha, hit, simulateQ_pure]

private def physicalCoin (n : Nat) : ProbComp (Fin (n + 1)) := liftM (unifSpec.query n)

private noncomputable def digestSign (secret : P256Scalar) (digest : BindingDigest) :
    ProbComp (Option (Signing.Signature P256Scalar)) :=
  Signing.randomizedSign p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative digest)

private def appendReply (log : SigningLog) (msg : ByteArray) (reply : Option (Signing.Signature P256Scalar)) : SigningLog :=
  (Signing.advanceLog (0, log) msg reply).2

/-- The virtual experiment explicitly queries its own SHA simulator before
each physical signature, sampling the randomized signature using that word. -/
noncomputable def virtualTargetRun {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (secret : P256Scalar) (P : OracleComp PublicPhysical A) : Cache → SigningLog → ProbComp (TargetOutcome A) :=
  OracleComp.recOn (motive := fun _ => Cache → SigningLog → ProbComp (TargetOutcome A)) P
    (fun out table log => pure ((some out, table), log)) fun t _ resume table log => match t with
      | .inl (.inl n) => physicalCoin n >>= fun coin => resume coin table log
      | .inl (.inr msg) => do
        let (word, table) ← fixedTargetSha classify targets msg table
        match word with
        | none => pure ((none, table), log)
        | some digest => do
          let reply ← digestSign secret digest
          resume reply table (appendReply log msg reply)
      | .inr key => do
        let (word, table) ← fixedTargetSha classify targets key table
        match word with
        | none => pure ((none, table), log)
        | some digest => resume digest table log

theorem virtualTargetRun_coin {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (secret : P256Scalar) (n : Nat) (next : Fin (n + 1) → OracleComp PublicPhysical A) (table : Cache) (log : SigningLog) :
    virtualTargetRun classify targets secret ((PublicPhysical.query (.inl (.inl n)) : OracleComp PublicPhysical _) >>= next) table log =
      ((unifSpec.query n : ProbComp _) >>= fun coin => virtualTargetRun classify targets secret (next coin) table log) := rfl

theorem virtualTargetRun_sign {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (secret : P256Scalar) (msg : ByteArray) (next : Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A)
    (table : Cache) (log : SigningLog) :
    virtualTargetRun classify targets secret ((PublicPhysical.query (.inl (.inr msg)) : OracleComp PublicPhysical _) >>= next) table log = (do
      let (value, table) ← fixedTargetSha classify targets msg table
      match value with
      | none => pure ((none, table), log)
      | some digest => do
        let reply ← Signing.randomizedSign p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative digest)
        virtualTargetRun classify targets secret (next reply) table (Signing.advanceLog (0, log) msg reply).2) := rfl

theorem virtualTargetRun_sha {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (secret : P256Scalar) (key : ByteArray) (next : BindingDigest → OracleComp PublicPhysical A) (table : Cache) (log : SigningLog) :
    virtualTargetRun classify targets secret ((PublicPhysical.query (.inr key) : OracleComp PublicPhysical _) >>= next) table log = (do
      let (value, table) ← fixedTargetSha classify targets key table
      match value with
      | none => pure ((none, table), log)
      | some digest => virtualTargetRun classify targets secret (next digest) table log) := rfl

/-- Test the immutable-digest condition only at signing nodes reachable in
the actual open target run. The same invariant carries a caller-selected
terminal condition for successful outcomes. -/
noncomputable def ReachableSignerAgreement {A : Type} (classify : B0Classifier)
    (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar)
    (terminal : A → Cache → SigningLog → Prop) (P : OracleComp PublicPhysical A) : Cache → SigningLog → Prop :=
  OracleComp.recOn (motive := fun _ => Cache → SigningLog → Prop) P terminal
    fun t _ resume table log => match t with
      | .inl (.inl n) => ∀ coin ∈ support (physicalCoin n), resume coin table log
      | .inl (.inr msg) =>
        fixedTargetSha classify targets msg table = pure (some (physicalSha msg), table) ∧
          ∀ reply ∈ support (digestSign secret (physicalSha msg)), resume reply table (appendReply log msg reply)
      | .inr key => ∀ digest table', (some digest, table') ∈ support (fixedTargetSha classify targets key table) →
          resume digest table' log

/-- Evaluate the actual open signer adapter with its immutable challenger and
the chosen XMD target replies. -/
noncomputable def immutableTargetRun {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar)
    (P : OracleComp PublicPhysical A) (table : Cache) (log : SigningLog) : ProbComp (TargetOutcome A) :=
  runTargetPhysical targets physicalSha secret (targetPhysicalClient classify P table) log

private theorem runTargetPhysical_bind {A B : Type} (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar)
    (P : OracleComp TargetPhysical A) (next : A → OracleComp TargetPhysical B) (log : SigningLog) :
    runTargetPhysical targets physicalSha secret (P >>= next) log =
      (runTargetPhysical targets physicalSha secret P log >>= fun z =>
        runTargetPhysical targets physicalSha secret (next z.1) z.2) := by
  simp only [runTargetPhysical, simulateQ_bind, StateT.run_bind]

private theorem physicalTarget_fixed {A : Type} (targets : TargetKey → Word48) (P : OracleComp TargetPort A) :
    simulateQ (resolveTargets targets) (Signing.ReplayAuxiliary.embed (Aux := ByteArray →ₒ Option (Signing.Signature P256Scalar)) P) =
      liftComp (simulateQ (Signing.Table.fixed targets) P) Physical := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp [Signing.ReplayAuxiliary.embed]
  | query_bind t next ih =>
    simp only [Signing.ReplayAuxiliary.embed, simulateQ_bind, simulateQ_spec_query, resolveTargets, Signing.Table.fixed]
      at ih ⊢
    cases t with
    | inl n =>
      rw [liftComp_bind, liftComp_liftM_query]
      exact bind_congr ih
    | inr key =>
      simp only [pure_bind]
      exact ih (targets key)

private theorem runTargetPhysical_embed {A : Type} (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar)
    (P : OracleComp TargetPort A) (log : SigningLog) :
    runTargetPhysical targets physicalSha secret
      (Signing.ReplayAuxiliary.embed (Aux := ByteArray →ₒ Option (Signing.Signature P256Scalar)) P) log =
      (fun a => (a, log)) <$> simulateQ (Signing.Table.fixed targets) P := by
  unfold runTargetPhysical
  rw [physicalTarget_fixed, OracleComp.liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t st
  rw [OracleComp.liftComp_query]
  change (simulateQ (Signing.signingImpl p256XModOrder p256Generator
    (InnerDigestSigning.p256Representative ∘ physicalSha) secret)
      (Physical.query (.inl t) : OracleComp Physical _)).run st = _
  rw [simulateQ_spec_query]
  exact Signing.signingCoins_run _ _ _ _ _ _

private theorem actualSign (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest)
    (secret : P256Scalar) (msg : ByteArray) (log : SigningLog) :
    runTargetPhysical targets physicalSha secret (TargetPhysical.query (.inr msg)) log =
      (fun reply => (reply, appendReply log msg reply)) <$> digestSign secret (physicalSha msg) := by
  rw [runTargetPhysical, simulateQ_spec_query]
  change (simulateQ (Signing.signingImpl p256XModOrder p256Generator
    (InnerDigestSigning.p256Representative ∘ physicalSha) secret)
      (Physical.query (.inr msg) : OracleComp Physical _)).run log = _
  rw [simulateQ_spec_query]
  exact Signing.signingRequest_run _ _ _ _ _ _

private theorem actualCoin (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest)
    (secret : P256Scalar) (n : Nat) (log : SigningLog) :
    runTargetPhysical targets physicalSha secret (TargetPhysical.query (.inl (.inl n))) log =
      (fun coin => (coin, log)) <$> physicalCoin n := by
  rw [runTargetPhysical, simulateQ_spec_query]
  change (simulateQ (Signing.signingImpl p256XModOrder p256Generator
    (InnerDigestSigning.p256Representative ∘ physicalSha) secret)
      (Physical.query (.inl n) : OracleComp Physical _)).run log = _
  rw [simulateQ_spec_query]
  exact Signing.signingCoins_run _ _ _ _ _ _

private theorem immutable_coin {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (n : Nat)
    (next : Fin (n + 1) → OracleComp PublicPhysical A) (table : Cache) (log : SigningLog) :
    immutableTargetRun classify targets physicalSha secret
      ((PublicPhysical.query (.inl (.inl n)) : OracleComp PublicPhysical _) >>= next) table log =
      (physicalCoin n >>= fun coin => immutableTargetRun classify targets physicalSha secret (next coin) table log) := by
  change runTargetPhysical targets physicalSha secret
    ((TargetPhysical.query (.inl (.inl n)) : OracleComp TargetPhysical _) >>= fun coin =>
      targetPhysicalClient classify (next coin) table) log = _
  rw [runTargetPhysical_bind, actualCoin, bind_map_left]
  rfl

private theorem immutable_sign {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (msg : ByteArray)
    (next : Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A) (table : Cache) (log : SigningLog) :
    immutableTargetRun classify targets physicalSha secret
      ((PublicPhysical.query (.inl (.inr msg)) : OracleComp PublicPhysical _) >>= next) table log =
      (digestSign secret (physicalSha msg) >>= fun reply =>
        immutableTargetRun classify targets physicalSha secret (next reply) table (appendReply log msg reply)) := by
  rw [immutableTargetRun, targetPhysical_sign, runTargetPhysical_bind, actualSign, bind_map_left]
  rfl

private theorem immutable_sha {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (key : ByteArray)
    (next : BindingDigest → OracleComp PublicPhysical A) (table : Cache) (log : SigningLog) :
    immutableTargetRun classify targets physicalSha secret ((PublicPhysical.query (.inr key) : OracleComp PublicPhysical _) >>= next)
      table log = (do
      let (word, table) ← fixedTargetSha classify targets key table
      match word with
      | none => pure ((none, table), log)
      | some digest => immutableTargetRun classify targets physicalSha secret (next digest) table log) := by
  rw [immutableTargetRun, targetPhysical_sha, runTargetPhysical_bind]
  change (runTargetPhysical targets physicalSha secret
    (Signing.ReplayAuxiliary.embed (Aux := ByteArray →ₒ Option (Signing.Signature P256Scalar))
      (targetClient classify (raw key) table)) log >>= _) = _
  rw [runTargetPhysical_embed, bind_map_left]
  apply bind_congr
  rintro ⟨(_ | answer), table'⟩
  · simp only [runTargetPhysical, simulateQ_pure, StateT.run_pure]
  · rfl

private theorem immutable_pure {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (out : A) (table : Cache) (log : SigningLog) :
    immutableTargetRun classify targets physicalSha secret (pure out) table log = pure ((some out, table), log) := by
  change runTargetPhysical targets physicalSha secret (pure (some out, table)) log = _
  simp only [runTargetPhysical, simulateQ_pure, StateT.run_pure]

/-- Composing a physical original callback with its replay carries the same
raw snapshot and the entire chronological signer log into the continuation. -/
theorem immutableTargetRun_bind {A B : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (next : A → OracleComp PublicPhysical B) (table : Cache) (log : SigningLog) :
    immutableTargetRun classify targets physicalSha secret (P >>= next) table log = (do
      let ((out, table), log) ← immutableTargetRun classify targets physicalSha secret P table log
      match out with
      | none => pure ((none, table), log)
      | some a => immutableTargetRun classify targets physicalSha secret (next a) table log) := by
  induction P using OracleComp.inductionOn generalizing table log with
  | pure _ => rw [pure_bind, immutable_pure, pure_bind]
  | query_bind t tail ih =>
    rw [bind_assoc]
    rcases t with (n | msg) | key
    · rw [immutable_coin, immutable_coin, bind_assoc]
      exact bind_congr fun coin => ih coin table log
    · rw [immutable_sign, immutable_sign, bind_assoc]
      exact bind_congr fun reply => ih reply table (appendReply log msg reply)
    · rw [immutable_sha, immutable_sha, bind_assoc]
      refine bind_congr fun z => ?_
      rcases z with ⟨(_ | answer), table'⟩
      · simp
      · exact ih answer table' log

theorem immutableTargetRun_log_extends {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (table : Cache) (log : SigningLog) (z : TargetOutcome A)
    (hs : z ∈ support (immutableTargetRun classify targets physicalSha secret P table log)) :
    ∃ later : SigningLog, z.2 = log ++ later := by
  induction P using OracleComp.inductionOn generalizing table log with
  | pure _ =>
    simp only [immutable_pure, support_pure, Set.mem_singleton_iff] at hs
    subst z
    exact ⟨[], by simp⟩
  | query_bind t next ih =>
    rcases t with (n | msg) | key
    · rw [immutable_coin, mem_support_bind_iff] at hs
      obtain ⟨coin, _, hr⟩ := hs
      exact ih coin table log hr
    · rw [immutable_sign, mem_support_bind_iff] at hs
      obtain ⟨reply, _, hr⟩ := hs
      obtain ⟨later, he⟩ := ih reply table (appendReply log msg reply) hr
      cases reply with
      | none => exact ⟨later, he⟩
      | some signature =>
        refine ⟨(msg, signature) :: later, ?_⟩
        simpa [appendReply, Signing.advanceLog, List.append_assoc] using he
    · rw [immutable_sha, mem_support_bind_iff] at hs
      obtain ⟨⟨(_ | answer), table'⟩, _, hr⟩ := hs
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        subst z
        exact ⟨[], by simp⟩
      · exact ih answer table' log hr

/-- Under one reachable-snapshot invariant, the arbitrary adaptive virtual
program and the actual open signer have the same joint outcome, final cache
and physical log. Successful outputs satisfy the invariant's terminal test. -/
theorem immutableTargetRun_agrees {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (terminal : A → Cache → SigningLog → Prop)
    (P : OracleComp PublicPhysical A) (table : Cache) (log : SigningLog)
    (h : ReachableSignerAgreement classify targets physicalSha secret terminal P table log) :
    immutableTargetRun classify targets physicalSha secret P table log =ᵈ virtualTargetRun classify targets secret P table log := by
  induction P using OracleComp.inductionOn generalizing table log with
  | pure _ => rw [immutable_pure]; rfl
  | query_bind t next ih =>
    rcases t with (n | msg) | key
    · rw [immutable_coin]
      change (physicalCoin n >>= _) =ᵈ (physicalCoin n >>= _)
      exact EvalDistEq.bind_congr_of_support _ (fun coin hc => ih coin table log (h coin hc))
    · rw [immutable_sign]
      change (digestSign secret (physicalSha msg) >>= _) =ᵈ (fixedTargetSha classify targets msg table >>= _)
      rw [h.1, pure_bind]
      exact EvalDistEq.bind_congr_of_support _ (fun reply hr => ih reply table (appendReply log msg reply) (h.2 reply hr))
    · rw [immutable_sha]
      change (fixedTargetSha classify targets key table >>= _) =ᵈ (fixedTargetSha classify targets key table >>= _)
      refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
      rcases z with ⟨(_ | digest), table'⟩
      · rfl
      · exact ih digest table' log (h digest table' hz)

theorem immutableTargetRun_terminal {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (terminal : A → Cache → SigningLog → Prop)
    (P : OracleComp PublicPhysical A) (table : Cache) (log : SigningLog)
    (h : ReachableSignerAgreement classify targets physicalSha secret terminal P table log)
    (out : A) (last : Cache) (finalLog : SigningLog)
    (hs : ((some out, last), finalLog) ∈ support (immutableTargetRun classify targets physicalSha secret P table log)) :
    terminal out last finalLog := by
  induction P using OracleComp.inductionOn generalizing table log with
  | pure original =>
    simp only [immutable_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hs
    rcases hs with ⟨⟨rfl, rfl⟩, rfl⟩
    exact h
  | query_bind t next ih =>
    rcases t with (n | msg) | key
    · rw [immutable_coin, mem_support_bind_iff] at hs
      obtain ⟨coin, hc, hr⟩ := hs
      exact ih coin table log (h coin hc) hr
    · rw [immutable_sign, mem_support_bind_iff] at hs
      obtain ⟨reply, hc, hr⟩ := hs
      exact ih reply table (appendReply log msg reply) (h.2 reply hc) hr
    · rw [immutable_sha, mem_support_bind_iff] at hs
      obtain ⟨⟨(_ | digest), table'⟩, hc, hr⟩ := hs
      · simp at hr
      · exact ih digest table' log (h digest table' hc) hr

/-- Each original byte message in the physical log has its immutable digest
held in the virtual SHA snapshot. -/
def SigningLogHeld (physicalSha : ByteArray → BindingDigest) (table : Cache) (log : SigningLog) : Prop :=
  ∀ entry ∈ log, table entry.1 = some (physicalSha entry.1)

/-- Along successful actual callbacks, a monotone raw target step and
reachable signer agreement carry the byte-digest witnesses for every
physical signature into the returned snapshot. Restoring a fork to a
previous snapshot preserves this property for that snapshot's prefix log. -/
theorem immutableTargetRun_logHeld {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (terminal : A → Cache → SigningLog → Prop)
    (P : OracleComp PublicPhysical A) (table : Cache) (log : SigningLog)
    (h : ReachableSignerAgreement classify targets physicalSha secret terminal P table log)
    (hLog : SigningLogHeld physicalSha table log) (out : A) (last : Cache) (finalLog : SigningLog)
    (hs : ((some out, last), finalLog) ∈ support (immutableTargetRun classify targets physicalSha secret P table log)) :
    SigningLogHeld physicalSha last finalLog := by
  induction P using OracleComp.inductionOn generalizing table log with
  | pure _ =>
    simp only [immutable_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hs
    rcases hs with ⟨⟨_, rfl⟩, rfl⟩
    exact hLog
  | query_bind t next ih =>
    rcases t with (n | msg) | key
    · rw [immutable_coin, mem_support_bind_iff] at hs
      obtain ⟨coin, hc, hr⟩ := hs
      exact ih coin table log (h coin hc) hLog hr
    · rw [immutable_sign, mem_support_bind_iff] at hs
      obtain ⟨reply, hc, hr⟩ := hs
      have hRead : (some (physicalSha msg), table) ∈ support (fixedTargetSha classify targets msg table) := by
        rw [h.1]
        simp
      have hCell := (targetClient_read_cell classify targets msg table (physicalSha msg) table hRead).2
      have hAppend : SigningLogHeld physicalSha table (appendReply log msg reply) := by
        intro entry member
        cases reply with
        | none => exact hLog entry member
        | some signature =>
          rcases List.mem_append.mp member with found | found
          · exact hLog entry found
          · have he : entry = (msg, signature) := List.mem_singleton.mp found
            subst entry
            exact hCell
      exact ih reply table (appendReply log msg reply) (h.2 reply hc) hAppend hr
    · rw [immutable_sha, mem_support_bind_iff] at hs
      obtain ⟨⟨(_ | digest), table'⟩, hc, hr⟩ := hs
      · simp at hr
      · have hall := (targetClient_read_cell classify targets key table digest table' hc).1
        exact ih digest table' log (h digest table' hc)
          (fun entry member => hall entry.1 _ (hLog entry member)) hr

def outsideHeldSigning (classify : B0Classifier) (physicalSha : ByteArray → BindingDigest)
    (before : Cache) : PublicPhysical.Domain → Bool
  | .inl (.inr msg) => decide (classify msg ≠ none ∨ before msg ≠ some (physicalSha msg))
  | _ => false

/-- A replay that signs only direct-address messages held in a common
pre-fork cache satisfies the adaptive signing part of the invariant. Later
public lookups extend the cache even when their addresses depend on replies. -/
theorem reachableSignerAgreement_prefilled {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (before table : Cache) (log : SigningLog) (kept : Extends before table)
    (budget : IsQueryBoundP P (fun t => outsideHeldSigning classify physicalSha before t = true) 0) :
    ReachableSignerAgreement classify targets physicalSha secret (fun _ _ _ => True) P table log := by
  induction P using OracleComp.inductionOn generalizing table log with
  | pure _ => exact True.intro
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    have hnext (x : PublicPhysical.Range t) :
        IsQueryBoundP (next x) (fun u => outsideHeldSigning classify physicalSha before u = true) 0 := by
      simpa only [Nat.zero_sub, ite_self] using budget.2 x
    rcases t with (n | msg) | key
    · exact fun coin _ => ih coin table log kept (hnext coin)
    · have good : classify msg = none ∧ before msg = some (physicalSha msg) := by
        simpa [outsideHeldSigning] using budget.1.resolve_right (Nat.not_lt_zero 0)
      exact ⟨fixedTargetSha_cached _ _ _ _ _ good.1 (kept msg _ good.2),
        fun reply _ => ih reply table (appendReply log msg reply) kept (hnext reply)⟩
    · intro digest table' hc
      have hStep := (targetClient_read_cell classify targets key table digest table' hc).1
      exact ih digest table' log (fun k value hv => hStep k value (kept k value hv)) (hnext digest)

section Registered

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

noncomputable def targetRegisteredScore (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (result : TargetOutcome (InnerDigestNative.Observation Out limbs cfg.reps)) : Bool :=
  result.1.1.elim false (fun obs => registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (obs, result.2))

/-- The actual registered callback's acceptance and freshness score uses the
same observation and original physical log in both target runs. -/
theorem targetRegisteredOriginal_agrees (GT HT : Tom) (valid : cfg.Valid) (parsed : ParsedBindingTail pg v)
    (k : I.K) (schemaWidth : Nat) (nonce : ByteArray) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (table : Cache)
    (h : ReachableSignerAgreement readAuthenticationB0 targets physicalSha secret (fun _ _ _ => True)
      (lowerExternal shake (registeredPass (profile := profile) pg v parsed P)) table []) :
    let pass := lowerExternal shake (registeredPass (profile := profile) pg v parsed P)
    let score := fun result => targetRegisteredScore (profile := profile) pg v GT HT valid k schemaWidth nonce result = true
    Pr{let z ← immutableTargetRun readAuthenticationB0 targets physicalSha secret pass table []}[score z] =
      Pr{let z ← virtualTargetRun readAuthenticationB0 targets secret pass table []}[score z] := by
  exact (immutableTargetRun_agrees _ _ _ _ _ _ _ _ h).prEvent_eq _

end Registered

abbrev TargetCandidate := ByteArray × Signing.Signature P256Scalar

/-- The successful recovered message reads the immutable digest before final
verification. A zero first signature scalar already makes the trial lose. -/
def AlignedCandidateDigest (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest)
    (candidate : TargetCandidate) (table : Cache) (_ : SigningLog) : Prop :=
  candidate.2.1 ≠ 0 → fixedTargetSha readAuthenticationB0 targets candidate.1 table =
    pure (some (physicalSha candidate.1), table)

open Classical in
noncomputable def virtualTargetScore (targets : TargetKey → Word48) (secret : P256Scalar) :
    TargetOutcome TargetCandidate → ProbComp Bool
  | ((none, _), _) => pure false
  | ((some (msg, signature), table), log) =>
    if signature.1 = 0 then pure false else do
      let (digest, _) ← fixedTargetSha readAuthenticationB0 targets msg table
      pure (digest.elim false fun word => decide (Signing.StrongWin p256XModOrder p256Generator (secret • p256Generator)
        (fun _ => InnerDigestSigning.p256Representative word) log msg signature))

/-- The actual named strong trial equals the virtual SHA strong score when
the same reachable invariant covers physical calls and the final candidate. -/
theorem targetStrongTrial_agrees (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray) (table : Cache)
    (secret : P256Scalar)
    (h : ReachableSignerAgreement readAuthenticationB0 targets physicalSha secret (AlignedCandidateDigest targets physicalSha)
      (externalLateAdversary shake client fallback (secret • p256Generator)) table []) :
    targetStrongTrial targets physicalSha shake client fallback table secret =ᵈ
      (virtualTargetRun readAuthenticationB0 targets secret
        (externalLateAdversary shake client fallback (secret • p256Generator)) table [] >>= virtualTargetScore targets secret) := by
  classical
  let actual := immutableTargetRun readAuthenticationB0 targets physicalSha secret
    (externalLateAdversary shake client fallback (secret • p256Generator)) table []
  have hr := immutableTargetRun_agrees _ _ _ _ _ _ _ _ h
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_left hr (virtualTargetScore targets secret))
  unfold targetStrongTrial
  change (actual >>= _) =ᵈ (actual >>= _)
  refine EvalDistEq.bind_congr_of_support _ fun z hs => ?_
  rcases z with ⟨⟨(_ | ⟨msg, signature⟩), last⟩, log⟩
  · rfl
  · have hc := immutableTargetRun_terminal _ _ _ _ _ _ _ _ h (msg, signature) last log hs
    by_cases hzero : signature.1 = 0
    · simp [virtualTargetScore, hzero, Signing.StrongWin, SignatureValid]
    · simp only [virtualTargetScore, ite_eq_right hzero, hc hzero, pure_bind, Option.elim_some]
      rfl

end DeviceBinding.SharedShaReplay

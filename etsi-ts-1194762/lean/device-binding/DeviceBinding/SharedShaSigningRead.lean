-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayAgreement

/-! # Reading the simulated SHA cell before forwarding a byte-signing query

Both experiments retain the cache returned by the read, even at the first
use of a signing address. The physical experiment forwards the original
message to the byte signer. A separate stopped experiment records the first
successful lookup whose digest differs from the signer's immutable digest.
-/
namespace DeviceBinding.SharedShaReplay.SigningRead
open OracleComp OracleSpec ENNReal SharedShaXmd
set_option exponentiation.threshold 1024
set_option maxRecDepth 3500

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- In the earlier adapter the signing node itself made no SHA query. Its
agreement condition therefore entailed that the message was already cached. -/
theorem priorAgreement_requires_cached {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physical : ByteArray → BindingDigest) (secret : P256Scalar) (msg : ByteArray)
    (next : Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A)
    (terminal : A → Cache → SigningLog → Prop) (table : Cache) (log : SigningLog)
    (agree : ReachableSignerAgreement classify targets physical secret terminal
      ((PublicPhysical.query (.inl (.inr msg)) : OracleComp PublicPhysical _) >>= next) table log) :
    table msg = some (physical msg) := by
  have hit : (some (physical msg), table) ∈ support (fixedTargetSha classify targets msg table) := by
    rw [agree.1]
    simp
  exact (targetClient_read_cell classify targets msg table _ _ hit).2

/-- Insert one public raw query before a physical signing operation. The
returned digest stays private to this adapter and the original message is
forwarded verbatim. -/
def preRead : QueryImpl PublicPhysical (OracleComp PublicPhysical)
  | .inl (.inl n) => PublicPhysical.query (.inl (.inl n))
  | .inl (.inr msg) => do
      let _ ← PublicPhysical.query (.inr msg)
      PublicPhysical.query (.inl (.inr msg))
  | .inr key => PublicPhysical.query (.inr key)

private inductive Endpoint where
  | virtual
  | physical
  | check
deriving DecidableEq

private noncomputable def execute {A : Type} (endpoint : Endpoint) (classify : B0Classifier)
    (targets : TargetKey → Word48) (physical : ByteArray → BindingDigest) (secret : P256Scalar)
    (P : OracleComp PublicPhysical A) : Cache → SigningLog → ProbComp (Option (TargetOutcome A)) :=
  OracleComp.recOn (motive := fun _ => Cache → SigningLog → ProbComp (Option (TargetOutcome A))) P
    (fun a c log => pure (some ((some a,c),log))) fun t _ next c log => match t with
    | .inl (.inl n) => physicalCoin n >>= fun a => next a c log
    | .inr key => do
      let (reply,c') ← fixedTargetSha classify targets key c
      match reply with
      | none => pure (some ((none,c'),log))
      | some a => next a c' log
    | .inl (.inr msg) => do
      let (reply,c') ← fixedTargetSha classify targets msg c
      match reply with
      | none => pure (some ((none,c'),log))
      | some d =>
        if endpoint = .check ∧ d ≠ physical msg then pure none else do
          let s ← digestSign secret (if endpoint = .physical then physical msg else d)
          next s c' (appendReply log msg s)

private theorem virtual_eq {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physical : ByteArray → BindingDigest) (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (c : Cache) (log : SigningLog) :
    execute .virtual classify targets physical secret P c log =
      some <$> virtualTargetRun classify targets secret P c log := by
  induction P using OracleComp.inductionOn generalizing c log with
  | pure a => rfl
  | query_bind t next ih =>
    rcases t with (n | msg) | key
    · rw [virtualTargetRun_coin, map_bind]
      exact bind_congr fun a => ih a _ _
    · rw [virtualTargetRun_sign, map_bind]
      apply bind_congr
      rintro ⟨(_ | d),c'⟩
      · simp
      · simp only [map_bind]
        exact bind_congr fun s => ih s _ _
    · rw [virtualTargetRun_sha, map_bind]
      apply bind_congr
      rintro ⟨(_ | d),c'⟩
      · simp
      · exact ih d _ _

private theorem physical_eq {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physical : ByteArray → BindingDigest) (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (c : Cache) (log : SigningLog) :
    execute .physical classify targets physical secret P c log =
      some <$> immutableTargetRun classify targets physical secret (simulateQ preRead P) c log := by
  induction P using OracleComp.inductionOn generalizing c log with
  | pure a => rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    rcases t with (n | msg) | key
    · simp only [preRead, immutable_coin, map_bind]
      exact bind_congr fun a => ih a _ _
    · simp only [preRead, bind_assoc, immutable_sha, map_bind]
      apply bind_congr
      rintro ⟨(_ | d),c'⟩
      · simp
      · rw [immutable_sign, map_bind]
        exact bind_congr fun s => ih s _ _
    · simp only [preRead, immutable_sha, map_bind]
      apply bind_congr
      rintro ⟨(_ | d),c'⟩
      · simp
      · exact ih d _ _

private def tested {A : Type} (event : A → Prop) : Option A → Prop
  | none => False
  | some a => event a

private theorem bind_event_le {A B C : Type} (draw : ProbComp A) (f : A → ProbComp B) (g : A → ProbComp C)
    (left : B → Prop) (right : C → Prop)
    (h : ∀ a, Pr{let z ← f a}[left z] ≤ Pr{let z ← g a}[right z]) :
    Pr{let z ← draw >>= f}[left z] ≤ Pr{let z ← draw >>= g}[right z] := by
  let _ : MeasurableSpace A := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  exact MeasureTheory.lintegral_mono h

private def Bracket {A : Type} (event : A → Prop) (ordinary stopped : ProbComp (Option A)) : Prop :=
  Pr{let z ← stopped}[tested event z] ≤ Pr{let z ← ordinary}[tested event z] ∧
  Pr{let z ← ordinary}[tested event z] ≤ Pr{let z ← stopped}[tested event z ∨ z = none]

private theorem bracket_self {A : Type} (event : A → Prop) (p : ProbComp (Option A)) : Bracket event p p :=
  ⟨le_rfl, prEvent_mono p _ _ fun _ h => Or.inl h⟩

private theorem bracket_stop {A : Type} (event : A → Prop) (p : ProbComp (Option A)) :
    Bracket event p (pure none) := by
  classical
  unfold Bracket
  constructor
  · simp [tested]
  · simp [tested]

private theorem bracket_bind {A B : Type} (event : B → Prop) (p : ProbComp A) (f g : A → ProbComp (Option B))
    (h : ∀ a, Bracket event (f a) (g a)) : Bracket event (p >>= f) (p >>= g) :=
  ⟨bind_event_le p g f _ _ fun a => (h a).1, bind_event_le p f g _ _ fun a => (h a).2⟩

private theorem compare_sign_draw {A S : Type} (event : A → Prop) (endpoint : Endpoint)
    (ordinary : endpoint ≠ .check) (d p : BindingDigest) (sign : BindingDigest → ProbComp S)
    (f g : S → ProbComp (Option A)) (h : ∀ s, Bracket event (f s) (g s)) :
    Bracket event
      (if endpoint = .check ∧ d ≠ p then pure none else sign (if endpoint = .physical then p else d) >>= f)
      (if Endpoint.check = .check ∧ d ≠ p then pure none else sign d >>= g) := by
  by_cases eq : d = p
  · subst d
    simpa [ordinary] using bracket_bind event (sign p) f g h
  · simpa [eq,ordinary] using bracket_stop event (sign (if endpoint = .physical then p else d) >>= f)

private theorem execute_sign {A : Type} (endpoint : Endpoint) (classify : B0Classifier)
    (targets : TargetKey → Word48) (physical : ByteArray → BindingDigest) (secret : P256Scalar)
    (msg : ByteArray) (next : Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A) (c : Cache) (log : SigningLog) :
    execute endpoint classify targets physical secret ((PublicPhysical.query (.inl (.inr msg)) :
      OracleComp PublicPhysical _) >>= next) c log = (do
        let (reply,c') ← fixedTargetSha classify targets msg c
        match reply with
        | none => pure (some ((none,c'),log))
        | some d =>
          if endpoint = .check ∧ d ≠ physical msg then pure none else
            digestSign secret (if endpoint = .physical then physical msg else d) >>= fun s =>
              execute endpoint classify targets physical secret (next s) c' (appendReply log msg s)) := rfl

private theorem execute_pure {A : Type} (endpoint : Endpoint) (classify : B0Classifier)
    (targets : TargetKey → Word48) (physical : ByteArray → BindingDigest) (secret : P256Scalar)
    (a : A) (c : Cache) (log : SigningLog) :
    execute endpoint classify targets physical secret (pure a) c log = pure (some ((some a,c),log)) := rfl

private theorem execute_coin {A : Type} (endpoint : Endpoint) (classify : B0Classifier)
    (targets : TargetKey → Word48) (physical : ByteArray → BindingDigest) (secret : P256Scalar)
    (n : Nat) (next : Fin (n+1) → OracleComp PublicPhysical A) (c : Cache) (log : SigningLog) :
    execute endpoint classify targets physical secret ((PublicPhysical.query (.inl (.inl n)) :
      OracleComp PublicPhysical _) >>= next) c log =
      (physicalCoin n >>= fun a => execute endpoint classify targets physical secret (next a) c log) := rfl

private theorem execute_sha {A : Type} (endpoint : Endpoint) (classify : B0Classifier)
    (targets : TargetKey → Word48) (physical : ByteArray → BindingDigest) (secret : P256Scalar)
    (key : ByteArray) (next : BindingDigest → OracleComp PublicPhysical A) (c : Cache) (log : SigningLog) :
    execute endpoint classify targets physical secret ((PublicPhysical.query (.inr key) :
      OracleComp PublicPhysical _) >>= next) c log = (do
        let (reply,c') ← fixedTargetSha classify targets key c
        match reply with
        | none => pure (some ((none,c'),log))
        | some d => execute endpoint classify targets physical secret (next d) c' log) := rfl

private theorem bracket_run {A : Type} (endpoint : Endpoint) (ordinary : endpoint ≠ .check)
    (classify : B0Classifier) (targets : TargetKey → Word48) (physical : ByteArray → BindingDigest)
    (secret : P256Scalar) (P : OracleComp PublicPhysical A) (c : Cache) (log : SigningLog)
    (event : TargetOutcome A → Prop) :
    Bracket event (execute endpoint classify targets physical secret P c log)
      (execute .check classify targets physical secret P c log) := by
  induction P using OracleComp.inductionOn generalizing c log with
  | pure a =>
    simp only [execute_pure]
    exact bracket_self _ _
  | query_bind t next ih =>
    rcases t with (n | msg) | key
    · simp only [execute_coin]
      exact bracket_bind event (physicalCoin n) _ _ fun a => ih a _ _
    · simp only [execute_sign]
      apply bracket_bind event (fixedTargetSha classify targets msg c)
      rintro ⟨(_ | d),c'⟩
      · exact bracket_self _ _
      · simpa only [reduceCtorEq, ite_false, true_and] using
          compare_sign_draw event endpoint ordinary d (physical msg) (digestSign secret) _ _
            (fun s => ih s c' (appendReply log msg s))
    · simp only [execute_sha]
      apply bracket_bind event (fixedTargetSha classify targets key c)
      rintro ⟨(_ | d),c'⟩
      · exact bracket_self _ _
      · exact ih d _ _

/-- This event is reached only on an actual signing request. The digest is
the answer returned by the shared simulator on precisely the requested bytes.
A first read whose value agrees with the physical signer incurs no loss. -/
noncomputable def mismatch {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physical : ByteArray → BindingDigest) (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (c : Cache) (log : SigningLog) : ENNReal :=
  Pr{let z ← execute .check classify targets physical secret P c log}[z = none]

/-- A byte-signing request at an already held, unmarked address incurs a
certain mismatch when the branch digest differs from the immutable digest. -/
theorem mismatch_cached_sign {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physical : ByteArray → BindingDigest) (secret : P256Scalar) (msg : ByteArray)
    (next : Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A) (c : Cache) (log : SigningLog)
    (unmarked : classify msg = none) {digest : BindingDigest}
    (held : c msg = some digest) (different : digest ≠ physical msg) :
    mismatch classify targets physical secret
      ((PublicPhysical.query (.inl (.inr msg)) : OracleComp PublicPhysical _) >>= next) c log = 1 := by
  have stop : execute .check classify targets physical secret
      ((PublicPhysical.query (.inl (.inr msg)) : OracleComp PublicPhysical _) >>= next) c log = pure none := by
    change (fixedTargetSha classify targets msg c >>= fun (reply, c') => match reply with
      | none => pure (some ((none,c'),log))
      | some d => if Endpoint.check = Endpoint.check ∧ d ≠ physical msg then pure none else do
          let s ← digestSign secret (if Endpoint.check = Endpoint.physical then physical msg else d)
          execute .check classify targets physical secret (next s) c' (appendReply log msg s)) = pure none
    simp [fixedTargetSha_cached classify targets msg c digest unmarked held, different]
  simp [mismatch, stop]

/-- The virtual signer and the open real byte signer agree up to the
probability of a digest discrepancy at an actual signing request. The score
can inspect the entire chronological log, including original and replay
signatures, and the final public cache. No prefilled signing cells are assumed. -/
theorem comparison {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physical : ByteArray → BindingDigest) (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (c : Cache) (log : SigningLog) (event : TargetOutcome A → Prop) :
    let virtual := Pr{let z ← virtualTargetRun classify targets secret P c log}[event z]
    let real := Pr{let z ← immutableTargetRun classify targets physical secret (simulateQ preRead P) c log}[event z]
    let loss := mismatch classify targets physical secret P c log
    virtual ≤ real + loss ∧ real ≤ virtual + loss := by
  dsimp only
  have v := bracket_run .virtual (by decide) classify targets physical secret P c log event
  have r := bracket_run .physical (by decide) classify targets physical secret P c log event
  unfold Bracket at v r
  rw [virtual_eq] at v
  rw [physical_eq] at r
  simp only [prEvent_map, tested] at v r
  have split := prEvent_or_le (execute .check classify targets physical secret P c log) (tested event) (· = none)
  exact ⟨v.2.trans (split.trans (add_le_add r.1 le_rfl)), r.2.trans (split.trans (add_le_add v.1 le_rfl))⟩

end DeviceBinding.SharedShaReplay.SigningRead

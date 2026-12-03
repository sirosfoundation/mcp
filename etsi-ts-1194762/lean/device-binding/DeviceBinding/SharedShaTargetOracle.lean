-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAuthenticationSchedule
import DeviceBinding.SharedShaCanonicalB0
import DeviceBinding.SharedShaReplay

/-! # Drawing fresh XMD targets from an external oracle

Keys in the target oracle are pairs (normalized DST, input message). The
client sees only the answer at its requested raw SHA address. Target-table
state and the XMD programming randomness belong to the simulation.
-/

namespace DeviceBinding.SharedShaXmd
open OracleComp OracleSpec ENNReal

abbrev TargetKey := ByteArray × ByteArray
abbrev TargetPort := Signing.Table.Spec TargetKey Word48
abbrev TargetCache := Signing.Table.Cache TargetKey Word48

private inductive TargetStep (A : Type) where
  | plain (answer : ProbComp A)
  | fetch (site : TargetKey) (answer : Word48 → ProbComp A)

private noncomputable def describeStep (classify : B0Classifier) (t : Raw.Domain) (table : Cache) :
    TargetStep (Option (Raw.Range t) × Cache) := match t with
  | .inl n => .plain (directStep (.inl n) table)
  | .inr key =>
    match classify key with
    | none => .plain (directStep (.inr key) table)
    | some site =>
      if table (b0Key site.2 site.1) = none then
        .fetch site fun target => programTarget table site.2 site.1 target >>= readExpanded key
      else .plain (lazyExpansion table site.2 site.1 >>= readExpanded key)

private noncomputable def TargetStep.asPublic {A : Type} : TargetStep A → OracleComp TargetPort A
  | .plain answer => liftComp answer TargetPort
  | .fetch site answer => do
    let word ← TargetPort.query (.inr site)
    liftComp (answer word) TargetPort

private noncomputable def TargetStep.asLocal {A : Type} : TargetStep A → ProbComp A
  | .plain answer => answer
  | .fetch _ answer => ($ᵗ Word48) >>= answer

private theorem localStep_law (classify : B0Classifier) (t : Raw.Domain) (table : Cache) :
    (describeStep classify t table).asLocal = authenticationShaStep classify true t table := by
  cases t with
  | inl n => rfl
  | inr key =>
    cases hc : classify key with
    | none => simp [describeStep, hc, TargetStep.asLocal, authenticationShaStep]
    | some site =>
      by_cases fresh : table (b0Key site.2 site.1) = none <;>
        simp [describeStep, hc, fresh, TargetStep.asLocal, authenticationShaStep, bind_assoc]

/-- Compile a raw client into a query program for the reduction's XMD word
oracle. Only first visits to a still-unfilled registered b0 request a target. -/
noncomputable def targetClient {A : Type} (classify : B0Classifier) (P : OracleComp Raw A) :
    Cache → OracleComp TargetPort (Option A × Cache) :=
  OracleComp.recOn (motive := fun _ => Cache → OracleComp TargetPort (Option A × Cache)) P
    (fun a table => pure (some a, table)) fun t _ resume table => do
      let z ← (describeStep classify t table).asPublic
      match z.1 with
      | none => pure (none, z.2)
      | some v => resume v z.2

private theorem target_query_bind {A : Type} (classify : B0Classifier)
    (t : Raw.Domain) (next : Raw.Range t → OracleComp Raw A) (table : Cache) :
    targetClient classify (Raw.query t >>= next) table = (do
      let z ← (describeStep classify t table).asPublic
      match z.1 with
      | none => pure (none, z.2)
      | some v => targetClient classify (next v) z.2) := rfl

/-- The same target cache is threaded across two physical computations.
A programming refusal terminates the composed client before its continuation. -/
theorem targetClient_bind {A B : Type} (classify : B0Classifier) (P : OracleComp Raw A)
    (next : A → OracleComp Raw B) (initial : Cache) :
    targetClient classify (P >>= next) initial = (do
      let z ← targetClient classify P initial
      match z.1 with
      | none => pure (none,z.2)
      | some v => targetClient classify (next v) z.2) := by
  induction P using OracleComp.inductionOn generalizing initial with
  | pure o =>
    rw [pure_bind, show targetClient classify (pure o) initial = pure (some o,initial) from rfl, pure_bind]
  | query_bind t k ih =>
    rw [bind_assoc, target_query_bind, target_query_bind, bind_assoc]
    apply bind_congr
    intro z
    cases h : z.1 with
    | none => simp
    | some a => exact ih a z.2

/-- Cached ordinary SHA addresses return the existing digest, without an
external call or a change to the simulated table. -/
theorem targetClient_direct_cached {A : Type} (classify : B0Classifier) (key : ByteArray)
    (next : BindingDigest → OracleComp Raw A) (table : Cache) (word : BindingDigest)
    (unmarked : classify key = none) (held : table key = some word) :
    targetClient classify (raw key >>= next) table = targetClient classify (next word) table := by
  rw [raw, target_query_bind]
  have h : directStep (.inr key) table = pure (some word, table) := by
    simp [directStep, runPublic, Signing.Table.impl, StateT.run, held]
  simp [describeStep, unmarked, TargetStep.asPublic, h]

theorem directStep_extends (t : Raw.Domain) (table : Cache)
    (z : Option (Raw.Range t) × Cache) (hz : z ∈ support (directStep t table)) :
    Extends table z.2 := by
  rw [directStep, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact SharedShaReplay.runPublic_extends _ _ r hr

private theorem direct_cell (key : ByteArray) (table : Cache)
    (z : Option BindingDigest × Cache) (hz : z ∈ support (directStep (.inr key) table)) :
    ∃ value, z.2 key = some value := by
  rw [directStep, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  simp only [runPublic, simulateQ_spec_query] at hr
  cases cell : table key with
  | some value =>
    have he : r = (value, table) := by simpa [Signing.Table.impl, StateT.run, cell] using hr
    exact ⟨value, he ▸ cell⟩
  | none =>
    simp [Signing.Table.impl, StateT.run, cell] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact ⟨v, Function.update_self ..⟩

theorem lazyExpansion_extends (table : Cache) (text dst : ByteArray) (z : ExpansionResult)
    (hz : z ∈ support (lazyExpansion table text dst)) : Extends table z.2 := by
  rw [lazyExpansion, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact SharedShaReplay.runPublic_extends _ _ r hr

/-- A target requested on a previous successful step has its first physical
digest in the raw table. The other raw cells may have been publicly queried
before the reduction began. -/
def TargetCovered (targets : TargetCache) (rawTable : Cache) : Prop :=
  ∀ site word, targets site = some word → ∃ d, rawTable (b0Key site.2 site.1) = some d


private def preserves {A : Type} (initial : Cache) (step : TargetStep (Option A × Cache)) : Prop :=
  match step with
  | .plain p => ∀ z ∈ support p, z.1 ≠ none → Extends initial z.2
  | .fetch site respond =>
      initial (b0Key site.2 site.1) = none ∧
        ∀ w z, z ∈ support (respond w) → z.1 ≠ none → Extends initial z.2 ∧
          ∃ d, z.2 (b0Key site.2 site.1) = some d

theorem readExpanded_accepts (key : ByteArray) (expansion : ExpansionResult)
    (z : Option BindingDigest × Cache) (hz : z ∈ support (readExpanded key expansion))
    (ok : z.1 ≠ none) : expansion.1 ≠ none ∧ Extends expansion.2 z.2 ∧ ∃ v, z.2 key = some v := by
  cases h : expansion.1 with
  | none =>
    have he : z = (none, expansion.2) := by simpa [readExpanded, h] using hz
    exact (ok (congrArg Prod.fst he)).elim
  | some w =>
    have hr : z ∈ support (directStep (.inr key) expansion.2) := by simpa only [readExpanded, h] using hz
    exact ⟨by simp, directStep_extends _ _ _ hr, direct_cell _ _ _ hr⟩

private theorem direct_read_cell (key : ByteArray) (table updated : Cache) (word : BindingDigest)
    (hit : (some word,updated) ∈ support (directStep (.inr key) table)) : updated key = some word := by
  cases old : table key with
  | some d =>
    have eq : (some word,updated) = (some d,table) := by
      simpa [directStep, runPublic, Signing.Table.impl, StateT.run, old] using hit
    rcases eq with ⟨⟩
    exact old
  | none =>
    simp [directStep, runPublic, Signing.Table.impl, StateT.run, old] at hit
    obtain ⟨d, _, hd, ht⟩ := hit
    exact Function.update_self ..

private theorem readExpanded_cell (key : ByteArray) (expansion : ExpansionResult) (word : BindingDigest)
    (updated : Cache) (hit : (some word,updated) ∈ support (readExpanded key expansion)) :
    updated key = some word := by
  cases he : expansion.1 with
  | none => simp [readExpanded, he] at hit
  | some _ => exact direct_read_cell key expansion.2 updated word (by simpa only [readExpanded, he] using hit)

private theorem fixedTarget_coins {A : Type} (targets : TargetKey → Word48) (P : ProbComp A) :
    simulateQ (Signing.Table.fixed targets) (liftComp P TargetPort) = P := by
  induction P using OracleComp.inductionOn with
  | pure o => simp
  | query_bind n next ih =>
    simp only [liftComp_bind, liftComp_liftM_query, simulateQ_bind, ih]
    rfl

/-- Every successful raw read returns the exact digest retained in its
snapshot and preserves earlier cells. This holds for arbitrary fixed XMD
replies, including a public initial-block query made before any signing. -/
theorem targetClient_read_cell (classify : B0Classifier) (targets : TargetKey → Word48)
    (key : ByteArray) (table : Cache) (word : BindingDigest) (updated : Cache)
    (hit : (some word,updated) ∈ support (simulateQ (Signing.Table.fixed targets)
      (targetClient classify (raw key) table))) : Extends table updated ∧ updated key = some word := by
  have single : targetClient classify (raw key) table = (describeStep classify (.inr key) table).asPublic := by
    rw [← bind_pure (raw key), raw, target_query_bind]
    conv_rhs => rw [← bind_pure (TargetStep.asPublic _)]
    apply bind_congr
    rintro ⟨answer,cache⟩
    cases answer <;> rfl
  rw [single] at hit
  cases hc : classify key with
  | none =>
    simp only [describeStep, hc, TargetStep.asPublic, fixedTarget_coins] at hit
    exact ⟨directStep_extends _ _ _ hit, direct_read_cell _ _ _ _ hit⟩
  | some site =>
    obtain ⟨dst,msg⟩ := site
    by_cases missing : table (b0Key msg dst) = none
    · simp only [describeStep, hc, missing, ite_true, TargetStep.asPublic, simulateQ_bind,
        simulateQ_spec_query, Signing.Table.fixed, pure_bind, fixedTarget_coins] at hit
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hit
      obtain ⟨accept,grows,_⟩ := readExpanded_accepts key r _ hz (by simp)
      have first := (programTarget_success hr accept 0).2.1
      exact ⟨fun k x h => grows k x (first k x h), readExpanded_cell _ _ _ _ hz⟩
    · simp only [describeStep, hc, missing, ite_false, TargetStep.asPublic, fixedTarget_coins] at hit
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hit
      obtain ⟨_,grows,_⟩ := readExpanded_accepts key r _ hz (by simp)
      have first := lazyExpansion_extends _ _ _ _ hr
      exact ⟨fun k x h => grows k x (first k x h), readExpanded_cell _ _ _ _ hz⟩

private theorem step_preserves (classify : B0Classifier)
    (sound : ∀ key dst msg, classify key = some (dst, msg) → key = b0Key msg dst)
    (t : Raw.Domain) (table : Cache) : preserves table (describeStep classify t table) := by
  cases t with
  | inl n => exact fun z hz _ => directStep_extends _ _ z hz
  | inr key =>
    cases hc : classify key with
    | none =>
      simpa only [describeStep, hc, preserves] using
        (fun z hz (_ : z.1 ≠ none) => directStep_extends (.inr key) table z hz)
    | some site =>
      obtain ⟨dst, msg⟩ := site
      have hk := sound key dst msg hc
      by_cases fresh : table (b0Key msg dst) = none
      · simp only [describeStep, hc, fresh, ite_true, preserves]
        refine ⟨trivial, ?_⟩
        intro w z hz ok
        obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨accept, grows, occupied⟩ := readExpanded_accepts key r z hz ok
        have first := (programTarget_success hr accept 0).2.1
        exact ⟨fun k x h => grows k x (first k x h), hk ▸ occupied⟩
      · simp only [describeStep, hc, fresh, ite_false, preserves]
        intro z hz ok
        obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        have first := lazyExpansion_extends table _ _ r hr
        have last := (readExpanded_accepts key r z hz ok).2.1
        exact fun k x h => last k x (first k x h)

private noncomputable def targetRun {A : Type} (P : OracleComp TargetPort A) (c : TargetCache) : ProbComp A :=
  Signing.Table.run (fun _ => $ᵗ Word48) P c

private theorem targetLift {A : Type} (U : ProbComp A) (c : TargetCache) :
    (simulateQ (Signing.Table.impl (fun _ : TargetKey => $ᵗ Word48)) (liftComp U TargetPort)).run c =
      (fun a => (a, c)) <$> U := by
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t σ
  rw [OracleComp.liftComp_query]
  change (simulateQ (Signing.Table.impl (fun _ => $ᵗ Word48))
    (liftM (TargetPort.query (.inl t)) : OracleComp TargetPort (unifSpec.Range t))).run σ = _
  rw [simulateQ_spec_query]
  simp [Signing.Table.impl, StateT.run_lift]

private theorem targetRun_lift_bind {A B : Type} (U : ProbComp A) (next : A → OracleComp TargetPort B)
    (c : TargetCache) : targetRun (liftComp U TargetPort >>= next) c = (U >>= fun a => targetRun (next a) c) := by
  simp only [targetRun, Signing.Table.run, simulateQ_bind, StateT.run_bind, targetLift, bind_map_left, map_bind]

private theorem targetRun_miss {A : Type} (site : TargetKey) (next : Word48 → OracleComp TargetPort A)
    (c : TargetCache) (miss : c site = none) :
    targetRun (TargetPort.query (.inr site) >>= next) c =
      (($ᵗ Word48) >>= fun word => targetRun (next word) (Function.update c site (some word))) := by
  simp only [targetRun, Signing.Table.run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
  simp [Signing.Table.impl, StateT.run, miss, bind_map_left]
  rfl


private theorem covered_mono {tc : TargetCache} {rc next : Cache} (h : TargetCovered tc rc)
    (grow : Extends rc next) : TargetCovered tc next := by
  intro site word hs
  obtain ⟨d, held⟩ := h site word hs
  exact ⟨d, grow _ _ held⟩

private theorem covered_insert {tc : TargetCache} {rc : Cache} (h : TargetCovered tc rc) (site : TargetKey)
    (w : Word48) (present : ∃ d, rc (b0Key site.2 site.1) = some d) :
    TargetCovered (Function.update tc site (some w)) rc := by
  intro other val cell
  by_cases eq : other = site
  · simpa only [eq] using present
  · exact h _ _ (by simpa only [Function.update_of_ne eq] using cell)

/-- An independent lazy oracle for the external target words gives the exact
programmed execution. A successful first query installs b0, so no successful
continuation can ask that target oracle for a fresh value at the same site. -/
theorem targetClient_lazy {A : Type} (classify : B0Classifier)
    (sound : ∀ key dst msg, classify key = some (dst, msg) → key = b0Key msg dst)
    (P : OracleComp Raw A) (rc : Cache) (tc : TargetCache) (covered : TargetCovered tc rc) :
    Signing.Table.run (fun _ => $ᵗ Word48) (targetClient classify P rc) tc =ᵈ
      runAuthenticationSha classify true P rc := by
  change targetRun _ _ =ᵈ _
  induction P using OracleComp.inductionOn generalizing rc tc with
  | pure o =>
    change Signing.Table.run _ (pure _) _ =ᵈ pure _
    simp [Signing.Table.run]
  | query_bind t next ih =>
    rw [target_query_bind, runAuthenticationSha_query_bind, ← localStep_law]
    have safe := step_preserves classify sound t rc
    generalize hd : describeStep classify t rc = desc at safe ⊢
    cases desc with
    | plain draw =>
      rw [TargetStep.asPublic, targetRun_lift_bind, TargetStep.asLocal]
      refine EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
      cases ha : z.1 with
      | none => simp [targetRun, Signing.Table.run]
      | some v => exact ih v z.2 tc (covered_mono covered (safe z hz (by simp [ha])))
    | fetch site respond =>
      obtain ⟨missRaw, preserve⟩ := safe
      have missTarget : tc site = none := by
        cases hh : tc site with
        | none => rfl
        | some w =>
          obtain ⟨d, has⟩ := covered site w hh
          simp [missRaw] at has
      rw [TargetStep.asPublic, TargetStep.asLocal, bind_assoc, targetRun_miss site _ tc missTarget, bind_assoc]
      refine EvalDistEq.bind_congr_of_support _ (fun w _ => ?_)
      rw [targetRun_lift_bind]
      refine EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
      cases ha : z.1 with
      | none => simp [targetRun, Signing.Table.run]
      | some v =>
        obtain ⟨grows, held⟩ := preserve w z hz (by simp [ha])
        exact ih v z.2 _ (covered_insert (covered_mono covered grows) site w held)

theorem registeredTargetClient_lazy {A : Type} (P : OracleComp Raw A) (rc : Cache) :
    Signing.Table.run (fun _ => $ᵗ Word48) (targetClient readAuthenticationB0 P rc) (fun _ => none) =ᵈ
      runAuthenticationSha readAuthenticationB0 true P rc := by
  apply targetClient_lazy
  · exact fun key dst msg h => ((readAuthenticationB0_spec key dst msg).mp h).2
  · intro _ _ he
    contradiction

/-- The probability of any observable success event of the ordinary public
client is bounded by an execution with the reduction's external XMD oracle,
plus the adaptive programming loss. The converse inequality is included to
transport a reduction's output back to the physical oracle. -/
theorem publicSha_externalTargets {A : Type} (P : OracleComp Raw A) (q : Nat)
    (queries : IsQueryBoundP P rawShaQuery q) (initial : Cache)
    (keys : Finset ByteArray) (covered : Covers keys initial) (event : A → Prop) :
    let physical := Pr{let x ← Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial}[event x]
    let simulated := Signing.Table.run (fun _ => $ᵗ Word48) (targetClient readAuthenticationB0 P initial) (fun _ => none)
    let reduced := Pr{let z ← simulated}[∃ x, z.1 = some x ∧ event x]
    let loss := (q : ℝ≥0∞) * stageLoss (keys.card + 4*q) 0
    physical ≤ reduced + loss ∧ reduced ≤ physical + loss := by
  dsimp only
  rw [(registeredTargetClient_lazy P initial).prEvent_eq]
  exact ⟨publicAuthenticationSha_pr_le_program _ P q queries initial keys covered event,
    authenticationSha_program_pr_le_public _ P q queries initial keys covered event⟩

abbrev chargedTarget (t : TargetPort.Domain) : Prop := t matches .inr _

private theorem targetLift_zero {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P TargetPort) chargedTarget 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, ← Nat.zero_add 0]
    apply isQueryBoundP_bind _ (fun a _ => ih a)
    exact (isQueryBoundP_query_iff _ _ 0).mpr (fun h => by simp [chargedTarget] at h)

private theorem targetStep_one {A : Type} (s : TargetStep A) :
    IsQueryBoundP s.asPublic chargedTarget 1 := by
  cases s with
  | plain answer => exact (targetLift_zero answer).mono (by decide)
  | fetch site answer =>
    unfold TargetStep.asPublic
    rw [← Nat.add_zero 1]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).mpr (fun _ => by decide))
      (fun a _ => targetLift_zero (answer a))

/-- The reduction requests at most one external word per physical SHA call,
independently of the number of private simulator coins. -/
theorem targetClient_queryBound {A : Type} (classify : B0Classifier) (P : OracleComp Raw A)
    (q : Nat) (hq : IsQueryBoundP P rawShaQuery q) (initial : Cache) :
    IsQueryBoundP (targetClient classify P initial) chargedTarget q := by
  induction P using OracleComp.inductionOn generalizing q initial with
  | pure o => exact isQueryBoundP_pure _ _ _
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [target_query_bind]
    cases t with
    | inl n =>
      change IsQueryBoundP (liftComp (directStep (.inl n) initial) TargetPort >>= _) _ _
      rw [← Nat.zero_add q]
      apply isQueryBoundP_bind (targetLift_zero _) (fun z _ => ?_)
      split
      · exact isQueryBoundP_pure _ _ _
      · rename_i a ha
        exact ih a q (by simpa [rawShaQuery] using hq.2 a) z.2
    | inr key =>
      have positive : 0 < q := hq.1.resolve_left (by simp [rawShaQuery])
      have hn : 1 + (q - 1) = q := by omega
      rw [← hn]
      apply isQueryBoundP_bind (targetStep_one _) (fun z _ => ?_)
      split
      · exact isQueryBoundP_pure _ _ _
      · rename_i a ha
        exact ih a (q-1) (by simpa only [rawShaQuery, ite_true] using hq.2 a) z.2

end DeviceBinding.SharedShaXmd

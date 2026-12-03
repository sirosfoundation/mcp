-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaSchedule
import DeviceBinding.SharedShaPublicSimulator

/-! # Programming at raw SHA query boundaries

An adaptive client's next query is interpreted before deciding whether there
is a registered scalar expansion to program. In particular, a direct public
SHA query may allocate an expansion before the client's first XMD call.
-/

namespace DeviceBinding.SharedShaXmd

open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- Recognize a SHA-256 initial-block address and return its (DST, message).
This can include both credential scalar and device-field expansions. -/
abbrev B0Classifier := ByteArray → Option (ByteArray × ByteArray)

/-- Count explicit raw SHA calls and exclude private coin requests. -/
abbrev rawShaQuery (t : Raw.Domain) : Prop := t matches .inr _

private def rawCost : Raw.Domain → Nat
  | .inl _ => 0
  | .inr _ => 1

/-- A requested coin or raw SHA value, together with the resulting table. -/
noncomputable def directStep (t : Raw.Domain) (table : Cache) :
    ProbComp (Option (Raw.Range t) × Cache) :=
  (fun z => (some z.1, z.2)) <$> runPublic (liftM (Raw.query t)) table

/-- Read the original raw query after successful expansion, or propagate a refusal. -/
noncomputable def readExpanded (key : ByteArray) (z : ExpansionResult) :
    ProbComp (Option BindingDigest × Cache) :=
  match z.1 with
  | none => pure (none, z.2)
  | some _ => directStep (.inr key) z.2

/-- A recognized first-block query performs the expansion before returning its
SHA reply. With programming enabled, only a missing first block takes a fresh
uniform target. A conflict at a seeded address aborts the experiment. -/
noncomputable def authenticationShaStep (classify : B0Classifier) (program : Bool)
    (t : Raw.Domain) (table : Cache) : ProbComp (Option (Raw.Range t) × Cache) :=
  match t with
  | .inl n => directStep (.inl n) table
  | .inr key =>
      match classify key with
      | none => directStep (.inr key) table
      | some (dst, text) =>
          let expansion :=
            if program = true ∧ table (b0Key text dst) = none then
              ($ᵗ Word48) >>= programTarget table text dst
            else lazyExpansion table text dst
          expansion >>= readExpanded key

/-- Execute an arbitrary adaptive SHA client. The continuation receives only
its requested SHA reply or private coin. The cache is available to the
interpreter throughout, and is returned externally for the quantitative proof. -/
noncomputable def runAuthenticationSha {Out : Type} (classify : B0Classifier) (program : Bool)
    (P : OracleComp Raw Out) : Cache → ProbComp (Option Out × Cache) :=
  OracleComp.recOn (motive := fun _ => Cache → ProbComp (Option Out × Cache)) P
    (fun o table => pure (some o, table)) fun t _ resume table =>
      authenticationShaStep classify program t table >>= fun z =>
        match z.1 with
        | none => pure (none, z.2)
        | some answer => resume answer z.2

@[simp] theorem runAuthenticationSha_pure {Out : Type} (classify : B0Classifier)
    (program : Bool) (out : Out) (table : Cache) :
    runAuthenticationSha classify program (pure out) table = pure (some out, table) := rfl

theorem runAuthenticationSha_query_bind {Out : Type} (classify : B0Classifier)
    (program : Bool) (t : Raw.Domain) (next : Raw.Range t → OracleComp Raw Out) (table : Cache) :
    runAuthenticationSha classify program (Raw.query t >>= next) table =
      authenticationShaStep classify program t table >>= fun z =>
        match z.1 with
        | none => pure (none, z.2)
        | some answer => runAuthenticationSha classify program (next answer) z.2 := rfl

/-- An accepted prefix passes its original result and the same SHA table to
the next stage. A programming refusal prevents later callbacks from running. -/
theorem runAuthenticationSha_bind {A B : Type} (classify : B0Classifier) (program : Bool)
    (P : OracleComp Raw A) (next : A → OracleComp Raw B) (table : Cache) :
    runAuthenticationSha classify program (P >>= next) table =
      runAuthenticationSha classify program P table >>= fun z =>
        match z.1 with
        | none => pure (none, z.2)
        | some a => runAuthenticationSha classify program (next a) z.2 := by
  induction P using OracleComp.inductionOn generalizing table with
  | pure a => simp
  | query_bind t tail ih =>
      simp only [bind_assoc, runAuthenticationSha_query_bind]
      refine bind_congr fun z => ?_
      cases hz : z.1 with
      | none => simp
      | some a => simpa only [hz] using ih a z.2

theorem authenticationShaStep_eager_query (classify : B0Classifier)
    (key : ByteArray) (table : Cache) :
    authenticationShaStep classify false (.inr key) table =
      (fun z => (some z.1, z.2)) <$> runPublic (eagerReadWith classify key) table := by
  cases h : classify key with
  | none =>
      simp only [authenticationShaStep, eagerReadWith, h, directStep, raw]
      rfl
  | some site =>
      obtain ⟨dst, text⟩ := site
      simp [authenticationShaStep, eagerReadWith, h, lazyExpansion, bind_map_left, readExpanded, directStep,
        runPublic, simulateQ_bind, StateT.run_bind, map_bind, raw]

private theorem runPublic_bind (A : Type) (Out : Type) (P : OracleComp Raw A)
    (next : A → OracleComp Raw Out) (table : Cache) :
    runPublic (P >>= next) table =
      runPublic P table >>= fun z => runPublic (next z.1) z.2 := by
  simp only [runPublic, simulateQ_bind, StateT.run_bind]

private theorem runPublic_hit (table : Cache) (key : ByteArray) (value : BindingDigest)
    (hit : table key = some value) : runPublic (raw key) table = pure (value, table) := by
  simp [runPublic, raw, Signing.Table.impl, StateT.run, hit]

private theorem programmedWith_public_requery {table later : Cache} {msg dst : ByteArray}
    {tape : ExpansionTape} {target : Word48}
    (ok : (programmedWith table msg dst tape).1 = some target)
    (extend : Extends (programmedWith table msg dst tape).2 later) :
    runPublic (expand msg dst) later = pure (target, later) := by
  cases hp : programExpansion table msg dst tape.1 tape.2.1 tape.2.2 with
  | none => simp [programmedWith, hp] at ok
  | some programmed =>
      have htarget : output tape.2.1 tape.2.2 = target := by simpa [programmedWith, hp] using ok
      have hExtend : Extends programmed later := by simpa only [programmedWith, hp] using extend
      obtain ⟨_, h0, h1, h2⟩ := programExpansion_consistent hp
      simp only [expand, runPublic_bind]
      rw [runPublic_hit later _ _ (hExtend _ _ h0), pure_bind,
        runPublic_hit later _ _ (hExtend _ _ h1), pure_bind,
        runPublic_hit later _ _ (hExtend _ _ h2), pure_bind, htarget]
      simp [runPublic]

/-- Every successful supplied target is reproduced by actual raw SHA queries
after any cache-preserving continuation. All three cells are hits, so the
public recomputation leaves the later cache unchanged. -/
theorem programTarget_public_requery {table later : Cache} {msg dst : ByteArray}
    {target : Word48} {result : ExpansionResult}
    (h : result ∈ support (programTarget table msg dst target)) (ok : result.1 ≠ none)
    (extend : Extends result.2 later) :
    runPublic (expand msg dst) later = pure (target, later) := by
  have htarget := (programTarget_success h ok 0).1
  rw [programTarget, support_map] at h
  obtain ⟨_, _, rfl⟩ := h
  exact programmedWith_public_requery htarget extend

/-- The two seeded addresses have a small conflict probability even for a
specific externally supplied target. Uniformity here is only for the privately
sampled b0 seed. The two address events need not be independent. -/
theorem programTarget_refusal_le (table : Cache) (msg dst : ByteArray) (target : Word48)
    (keys : Finset ByteArray) (hcover : Covers keys table) (h0 : table (b0Key msg dst) = none) :
    Pr{let result ← programTarget table msg dst target}[result.1 = none] ≤ stageLoss keys.card 0 := by
  let round1 (b0 : BindingDigest) := blockKey b0.val 1 dst
  let round2 (b0 : BindingDigest) := blockKey (b0.val ^^^ target.1.val) 2 dst
  have hit {key : BindingDigest → ByteArray} (hinj : Function.Injective key) :
      Pr{let r ← $ᵗ (BindingDigest × Prefix128)}[key r.1 ∈ keys] ≤
        (keys.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    rw [SampleableType.prEvent_uniformSample_fst (β := Prefix128) (fun b => key b ∈ keys)]
    apply prEvent_hits_finset
    intro k
    simpa only [BindingDigest, Nat.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      SampleableType.prEvent_uniformSample_apply_eq_le hinj k
  have h1 := hit (key := round1) (blockKey_digest_injective 1 dst)
  have h2 := hit (key := round2) (blockKey_digest_xor_injective target.1 dst)
  rw [programTarget, prEvent_map]
  refine (prEvent_mono _ _ (fun r : BindingDigest × Prefix128 => round1 r.1 ∈ keys ∨ round2 r.1 ∈ keys)
    (fun r failure => ?_)).trans ((prEvent_or_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  · rw [programmedWith_failure_iff, programmingConflict] at failure
    rcases failure with ⟨old, h, _⟩ | ⟨old, h, _⟩ | ⟨old, h, _⟩
    · rw [h0] at h
      cases h
    · exact Or.inl (hcover _ (show table (round1 r.1) ≠ none from by rw [show table (round1 r.1) = some old from h]; simp))
    · exact Or.inr (hcover _ (show table (round2 r.1) ≠ none from by rw [show table (round2 r.1) = some old from h]; simp))
  · rw [stageLoss, mul_zero, zero_add, two_mul, add_mul]

/-- The ordinary interpreter exactly realizes eager raw execution, including
its final private table. -/
theorem runAuthenticationSha_ordinary_eager {Out : Type} (classify : B0Classifier)
    (P : OracleComp Raw Out) (table : Cache) :
    runAuthenticationSha classify false P table =
      (fun z => (some z.1, z.2)) <$> runPublic (simulateQ (eagerImplWith classify) P) table := by
  induction P using OracleComp.inductionOn generalizing table with
  | pure out => simp [runPublic]
  | query_bind t next ih =>
      have hstep : authenticationShaStep classify false t table =
          (fun z => (some z.1, z.2)) <$> runPublic (eagerImplWith classify t) table := by
        cases t with
        | inl n => rfl
        | inr key => exact authenticationShaStep_eager_query classify key table
      rw [runAuthenticationSha_query_bind, hstep, bind_map_left, simulateQ_bind, simulateQ_spec_query,
        runPublic_bind, map_bind]
      exact bind_congr fun z => ih z.1 z.2

/-- Eager completion is unobservable by the raw-query client. This compares
only the externally returned output, since eager execution fills some cells
before the client asks for them. -/
theorem runAuthenticationSha_ordinary_output {Out : Type} (classify : B0Classifier)
    (P : OracleComp Raw Out) (table : Cache) :
    Prod.fst <$> runAuthenticationSha classify false P table =ᵈ
      some <$> Signing.Table.run (fun _ => $ᵗ BindingDigest) P table := by
  rw [runAuthenticationSha_ordinary_eager]
  simpa only [Signing.Table.run, runPublic, Functor.map_map, Function.comp_def] using
    (eagerClientWith_fromCache classify P table).map some

private theorem directStep_cover (t : Raw.Domain) (table : Cache) (keys : Finset ByteArray)
    (hc : Covers keys table) {z : Option (Raw.Range t) × Cache}
    (hz : z ∈ support (directStep t table)) :
    ∃ seen : Finset ByteArray, seen.card ≤ keys.card + rawCost t ∧
      Covers seen z.2 := by
  rw [directStep, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hq : IsQueryBoundP (liftM (Raw.query t) : OracleComp Raw (Raw.Range t)) rawShaQuery
      (rawCost t) := by
    rw [isQueryBoundP_query_iff]
    cases t <;> simp [rawCost]
  exact runPublic_cover _ table keys hc _ hq r hr

private theorem readExpanded_cover (key : ByteArray) (expansion : ExpansionResult) (keys : Finset ByteArray)
    (hc : Covers keys expansion.2) {z : Option BindingDigest × Cache}
    (hz : z ∈ support (readExpanded key expansion)) :
    ∃ seen : Finset ByteArray, seen.card ≤ keys.card + 1 ∧ Covers seen z.2 := by
  cases h : expansion.1 with
  | none =>
      simp only [readExpanded, h, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨keys, Nat.le_add_right _ _, hc⟩
  | some out =>
      simp only [readExpanded, h] at hz
      exact directStep_cover (.inr key) expansion.2 keys hc hz

private theorem authenticationShaStep_cover (classify : B0Classifier) (program : Bool) (t : Raw.Domain)
    (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table)
    {z : Option (Raw.Range t) × Cache} (hz : z ∈ support (authenticationShaStep classify program t table)) :
    ∃ seen : Finset ByteArray, seen.card ≤ keys.card + 4 * rawCost t ∧
      Covers seen z.2 := by
  cases t with
  | inl n => exact directStep_cover (.inl n) table keys hc hz
  | inr key =>
      cases hclass : classify key with
      | none =>
          obtain ⟨seen, hs, hc⟩ := directStep_cover (.inr key) table keys hc
            (by simpa only [authenticationShaStep, hclass] using hz)
          exact ⟨seen, hs.trans (by simp only [rawCost]; omega), hc⟩
      | some site =>
          let dst := site.1
          simp only [authenticationShaStep, hclass, mem_support_bind_iff] at hz
          obtain ⟨expansion, he, hz⟩ := hz
          have hExpand : ∃ seen : Finset ByteArray, seen.card ≤ keys.card + 3 ∧ Covers seen expansion.2 := by
            by_cases hf : program = true ∧ table (b0Key site.2 dst) = none
            · have he' : expansion ∈ support (($ᵗ Word48) >>= programTarget table site.2 dst) := by
                simpa only [dst, ite_eq_left hf] using he
              obtain ⟨target, _, ht⟩ := (mem_support_bind_iff _ _ _).1 he'
              exact programTarget_cover table site.2 dst target keys hc ht
            · have he' : expansion ∈ support (lazyExpansion table site.2 dst) := by
                simpa only [dst, ite_eq_right hf] using he
              exact lazyExpansion_cover table site.2 dst keys hc he'
          obtain ⟨seen, hs, hc⟩ := hExpand
          obtain ⟨all, ha, hc⟩ := readExpanded_cover key expansion seen hc hz
          exact ⟨all, ha.trans (by simp only [rawCost]; omega), hc⟩

private theorem authenticationShaStep_tv (classify : B0Classifier) (key : ByteArray)
    (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table) :
    letI : MeasurableSpace (Option (Raw.Range (.inr key)) × Cache) := ⊤
    measureETVDist (authenticationShaStep classify false (.inr key) table)
      (authenticationShaStep classify true (.inr key) table) ≤ stageLoss keys.card 0 := by
  let : MeasurableSpace (Option (Raw.Range (.inr key)) × Cache) := ⊤
  cases hclass : classify key with
  | none => simp [authenticationShaStep, hclass]
  | some site =>
      obtain ⟨dst, text⟩ := site
      by_cases hf : table (b0Key text dst) = none
      · simpa [authenticationShaStep, hclass, hf, stageLoss] using
          lazyExpansion_target_context_tv table text dst keys hc hf (readExpanded key)
      · simp [authenticationShaStep, hclass, hf]

private theorem continue_tv {A B : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] (draw : ProbComp A) (f g : A → ProbComp B) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support draw, measureETVDist (f a) (g a) ≤ ε) :
    measureETVDist (draw >>= f) (draw >>= g) ≤ ε := by
  have he := measureETVDist_bind_bind_le_lintegral draw f g Measurable.of_discrete Measurable.of_discrete
    (fun _ => ε) (ae_evalDist_of_forall_mem_support draw h)
  simpa using he

private theorem stageLoss_card_mono {a b : Nat} (h : a ≤ b) :
    stageLoss a 0 ≤ stageLoss b 0 := by
  simp only [stageLoss, mul_zero, zero_add]
  gcongr

/-- Bound adaptive fresh-target programming by an actual raw query budget.
Coin queries incur no loss and consume none of that budget. The cache bound
allows three XMD reads and a final raw read per classified operation. -/
theorem runAuthenticationSha_tv_bound {Out : Type} (classify : B0Classifier) (P : OracleComp Raw Out)
    (q limit : Nat) (hq : IsQueryBoundP P rawShaQuery q) (table : Cache)
    (keys : Finset ByteArray) (hc : Covers keys table) (hlimit : keys.card + 4 * q ≤ limit) :
    letI : MeasurableSpace (Option Out × Cache) := ⊤
    measureETVDist (runAuthenticationSha classify false P table)
      (runAuthenticationSha classify true P table) ≤ (q : ℝ≥0∞) * stageLoss limit 0 := by
  let : MeasurableSpace (Option Out × Cache) := ⊤
  induction P using OracleComp.inductionOn generalizing q table keys with
  | pure out => simp
  | query_bind t next ih =>
      rw [isQueryBoundP_query_bind_iff] at hq
      simp only [runAuthenticationSha_query_bind]
      let old (z : Option (Raw.Range t) × Cache) : ProbComp (Option Out × Cache) := match z.1 with
        | none => pure (none, z.2)
        | some a => runAuthenticationSha classify false (next a) z.2
      let new (z : Option (Raw.Range t) × Cache) : ProbComp (Option Out × Cache) := match z.1 with
        | none => pure (none, z.2)
        | some a => runAuthenticationSha classify true (next a) z.2
      let : MeasurableSpace (Option (Raw.Range t) × Cache) := ⊤
      let A := authenticationShaStep classify false t table
      let B := authenticationShaStep classify true t table
      have hnext : measureETVDist (B >>= old) (B >>= new) ≤
          ((q - rawCost t : Nat) : ℝ≥0∞) * stageLoss limit 0 := by
        apply continue_tv
        intro z hz
        obtain ⟨seen, hseen, hcover⟩ := authenticationShaStep_cover classify true t table keys hc hz
        cases ha : z.1 with
        | none => simp [old, new, ha]
        | some a =>
            have hbudget : IsQueryBoundP (next a) rawShaQuery (q - rawCost t) := by
              cases t with
              | inl n => simpa [rawShaQuery, rawCost] using hq.2 a
              | inr key => simpa [rawShaQuery, rawCost] using hq.2 a
            simpa only [old, new, ha] using
              ih a (q - rawCost t) hbudget z.2 seen hcover (by
                cases t with
                | inl n => simp only [rawCost, Nat.sub_zero] at *; omega
                | inr key =>
                    have hpos : 0 < q := hq.1.resolve_left (by simp)
                    simp only [rawCost, mul_one] at *
                    omega)
      change measureETVDist (A >>= old) (B >>= new) ≤ _
      cases t with
      | inl n =>
          have hab : A = B := rfl
          rw [hab]
          simpa only [rawCost, Nat.sub_zero] using hnext
      | inr key =>
          have hpos : 0 < q := hq.1.resolve_left (by simp)
          have hstep : measureETVDist A B ≤ stageLoss limit 0 :=
            (authenticationShaStep_tv classify key table keys hc).trans
              (stageLoss_card_mono (by omega))
          refine (measureETVDist_triangle _ (B >>= old) _).trans
            ((add_le_add ((measureETVDist_bind_le A B old Measurable.of_discrete).trans hstep) hnext).trans_eq ?_)
          have hsum : 1 + (q - 1) = q := by omega
          calc
            stageLoss limit 0 + ((q - rawCost (.inr key) : Nat) : ℝ≥0∞) * stageLoss limit 0 =
                ((1 : ℝ≥0∞) + ((q - 1 : Nat) : ℝ≥0∞)) * stageLoss limit 0 := by
                  simp only [rawCost, add_mul, one_mul]
            _ = (q : ℝ≥0∞) * stageLoss limit 0 := by
              exact congrArg (· * stageLoss limit 0) (by exact_mod_cast hsum)

/-- Only each raw SHA reply is available to the client. A public success
event may therefore be stated on its output alone. -/
theorem authenticationSha_pr_le_program {Out : Type} (classify : B0Classifier)
    (P : OracleComp Raw Out) (q : Nat) (hq : IsQueryBoundP P rawShaQuery q)
    (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table) (win : Out → Prop) :
    Pr{let z ← runAuthenticationSha classify false P table}[∃ out, z.1 = some out ∧ win out] ≤
      Pr{let z ← runAuthenticationSha classify true P table}[∃ out, z.1 = some out ∧ win out] +
        (q : ℝ≥0∞) * stageLoss (keys.card + 4 * q) 0 := by
  let : MeasurableSpace (Option Out × Cache) := ⊤
  exact (prEvent_le_prEvent_add_measureETVDist _ _ _ Measurable.of_discrete).trans
    (add_le_add le_rfl (runAuthenticationSha_tv_bound classify P q _ hq table keys hc le_rfl))

private theorem runAuthenticationSha_ordinary_prEvent {Out : Type} (classify : B0Classifier)
    (P : OracleComp Raw Out) (table : Cache) (win : Out → Prop) :
    Pr{let z ← runAuthenticationSha classify false P table}[∃ out, z.1 = some out ∧ win out] =
      Pr{let out ← Signing.Table.run (fun _ => $ᵗ BindingDigest) P table}[win out] := by
  have hlaw := (runAuthenticationSha_ordinary_output classify P table).prEvent_eq
    (fun z => ∃ out, z = some out ∧ win out)
  rw [prEvent_map, prEvent_map] at hlaw
  simpa only [Option.some.injEq, exists_eq_left'] using hlaw

/-- Apply the quantitative programming transition directly to a public raw
SHA client. Its success probability is defined in the ordinary lazy-table
experiment, without any visibility into that table. -/
theorem publicAuthenticationSha_pr_le_program {Out : Type} (classify : B0Classifier)
    (P : OracleComp Raw Out) (q : Nat) (hq : IsQueryBoundP P rawShaQuery q)
    (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table) (win : Out → Prop) :
    Pr{let out ← Signing.Table.run (fun _ => $ᵗ BindingDigest) P table}[win out] ≤
      Pr{let z ← runAuthenticationSha classify true P table}[∃ out, z.1 = some out ∧ win out] +
        (q : ℝ≥0∞) * stageLoss (keys.card + 4 * q) 0 := by
  rw [← runAuthenticationSha_ordinary_prEvent classify P table win]
  exact authenticationSha_pr_le_program classify P q hq table keys hc win

/-- A success event of a programmed callback can be returned to its physical
raw SHA experiment at the same cost and with the same initial cache. -/
theorem authenticationSha_program_pr_le_public {Out : Type} (classify : B0Classifier)
    (P : OracleComp Raw Out) (q : Nat) (hq : IsQueryBoundP P rawShaQuery q)
    (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table) (win : Out → Prop) :
    Pr{let z ← runAuthenticationSha classify true P table}[∃ out, z.1 = some out ∧ win out] ≤
      Pr{let out ← Signing.Table.run (fun _ => $ᵗ BindingDigest) P table}[win out] +
        (q : ℝ≥0∞) * stageLoss (keys.card + 4 * q) 0 := by
  let : MeasurableSpace (Option Out × Cache) := ⊤
  rw [← runAuthenticationSha_ordinary_prEvent classify P table win]
  have htv := runAuthenticationSha_tv_bound classify P q _ hq table keys hc le_rfl
  rw [measureETVDist_comm] at htv
  exact (prEvent_le_prEvent_add_measureETVDist _ _ _ Measurable.of_discrete).trans
    (add_le_add le_rfl htv)

end DeviceBinding.SharedShaXmd

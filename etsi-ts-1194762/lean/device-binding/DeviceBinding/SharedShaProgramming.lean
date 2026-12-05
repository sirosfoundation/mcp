-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaXmd
import VCVio.EvalDist.MeasureTVDist.Bind
import VCVio.EvalDist.ProbabilityBounds

/-! # Programming one public XMD expansion in a lazy shared SHA table -/

namespace DeviceBinding.SharedShaXmd

open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

abbrev ExpansionTape := BindingDigest × BindingDigest × BindingDigest
abbrev ExpansionResult := Option Word48 × Cache

/-- The three independent candidate digests. The first and high half of the
second output block supply the uniform programmed 48-byte word. -/
noncomputable def expansionTape : ProbComp ExpansionTape := $ᵗ ExpansionTape

private def readWith (table : Cache) (key : ByteArray) (candidate : BindingDigest) :
    BindingDigest × Cache :=
  match table key with
  | some old => (old, table)
  | none => (candidate, Function.update table key (some candidate))

/-- The actual public XMD implementation against the finite lazy raw table. -/
noncomputable def lazyExpansion (table : Cache) (msg dst : ByteArray) : ProbComp ExpansionResult :=
  (fun z => (some z.1, z.2)) <$>
    (simulateQ (Signing.Table.impl (fun _ => $ᵗ BindingDigest)) (expand msg dst)).run table

private def lazyExpansionWith (table : Cache) (msg dst : ByteArray) (t : ExpansionTape) :
    ExpansionResult :=
  let (b0, t0) := readWith table (b0Key msg dst) t.1
  let (b1, t1) := readWith t0 (blockKey b0.val 1 dst) t.2.1
  let (b2, t2) := readWith t1 (blockKey (b0.val ^^^ b1.val) 2 dst) t.2.2
  (some (output b1 b2), t2)

/-- Program the proposed XMD word by extending the raw table. On a conflict
return failure and preserve the original table. -/
def programmedWith (table : Cache) (msg dst : ByteArray) (t : ExpansionTape) : ExpansionResult :=
  match programExpansion table msg dst t.1 t.2.1 t.2.2 with
  | some updated => (some (output t.2.1 t.2.2), updated)
  | none => (none, table)

noncomputable def programmedExpansion (table : Cache) (msg dst : ByteArray) : ProbComp ExpansionResult :=
  programmedWith table msg dst <$> expansionTape

/-- A cache conflict changes a previously stored digest. An agreeing hit is
permitted by the guard, though the coupling below charges all hits. -/
def programmingConflict (table : Cache) (msg dst : ByteArray) (t : ExpansionTape) : Prop :=
  (∃ old, table (b0Key msg dst) = some old ∧ old ≠ t.1) ∨
  (∃ old, table (blockKey t.1.val 1 dst) = some old ∧ old ≠ t.2.1) ∨
  (∃ old, table (blockKey (t.1.val ^^^ t.2.1.val) 2 dst) = some old ∧ old ≠ t.2.2)

/-- This is the exact rejection event of the atomic programming operation. -/
theorem programmedWith_failure_iff (table : Cache) (msg dst : ByteArray) (t : ExpansionTape) :
    (programmedWith table msg dst t).1 = none ↔ programmingConflict table msg dst t := by
  have h : (programmedWith table msg dst t).1 = none ↔
      ¬ ∃ updated, programExpansion table msg dst t.1 t.2.1 t.2.2 = some updated := by
    cases hp : programExpansion table msg dst t.1 t.2.1 t.2.2 <;> simp [programmedWith, hp]
  classical
  rw [h, programExpansion_succeeds_iff, programmingConflict]
  simp only [not_and_or, not_forall, exists_prop]

/-- The actual table returned on success publicly recomputes the selected word. -/
theorem programmedWith_recomputed {table : Cache} {msg dst : ByteArray} {t : ExpansionTape}
    {w : Word48} (h : (programmedWith table msg dst t).1 = some w) (fallback : BindingDigest) :
    Extends table (programmedWith table msg dst t).2 ∧
      fixedExpand (fun key => ((programmedWith table msg dst t).2 key).getD fallback) msg dst = w := by
  cases hp : programExpansion table msg dst t.1 t.2.1 t.2.2 with
  | none => simp [programmedWith, hp] at h
  | some updated =>
    have he : output t.2.1 t.2.2 = w := by simpa [programmedWith, hp] using h
    simp only [programmedWith, hp]
    exact ⟨(programExpansion_consistent hp).1, (programExpansion_recomputed hp fallback).trans he⟩

/-- The coupling's bad event is an existing entry at any proposed raw address. -/
def priorHit (table : Cache) (msg dst : ByteArray) (t : ExpansionTape) : Prop :=
  table (b0Key msg dst) ≠ none ∨
  table (blockKey t.1.val 1 dst) ≠ none ∨
  table (blockKey (t.1.val ^^^ t.2.1.val) 2 dst) ≠ none

private theorem expansion_agrees_of_no_hit (table : Cache) (msg dst : ByteArray) (t : ExpansionTape)
    (h : ¬ priorHit table msg dst t) : lazyExpansionWith table msg dst t = programmedWith table msg dst t := by
  rcases t with ⟨b0, b1, b2⟩
  let k0 := b0Key msg dst
  let k1 := blockKey b0.val 1 dst
  let k2 := blockKey (b0.val ^^^ b1.val) 2 dst
  change ¬ (table k0 ≠ none ∨ table k1 ≠ none ∨ table k2 ≠ none) at h
  obtain ⟨h0, h12⟩ := not_or.mp h
  obtain ⟨h1, h2⟩ := not_or.mp h12
  have h10 : k1 ≠ k0 := (b0Key_ne_blockKey msg dst b0.val 1).symm
  have h20 : k2 ≠ k0 := (b0Key_ne_blockKey msg dst (b0.val ^^^ b1.val) 2).symm
  have h21 : k2 ≠ k1 := (blockKeys_round_ne b0.val (b0.val ^^^ b1.val) dst dst).symm
  dsimp only [k0, k1, k2] at h0 h1 h2 h10 h20 h21
  simp [lazyExpansionWith, programmedWith, programExpansion, program, readWith,
    not_ne_iff.mp h0, not_ne_iff.mp h1, not_ne_iff.mp h2, h10, h20, h21]

private theorem rawRead_eq (table : Cache) (key : ByteArray) :
    (simulateQ (Signing.Table.impl (fun _ => $ᵗ BindingDigest)) (raw key)).run table =ᵈ
      readWith table key <$> ($ᵗ BindingDigest) := by
  simp only [raw, simulateQ_spec_query, Signing.Table.impl, StateT.run]
  cases h : table key with
  | none =>
      have hr : readWith table key = fun b => (b, Function.update table key (some b)) := by
        funext b
        unfold readWith
        rw [h]
      rw [hr]
      rfl
  | some old =>
      simp only [readWith, h, map_eq_bind_pure_comp, Function.comp_def]
      exact (EvalDistEq.bind_const _ _).symm

/-- Reserving three independent digests in advance preserves the public lazy
experiment, including the final raw table and any previously cached answer. -/
theorem lazyExpansion_tape (table : Cache) (msg dst : ByteArray) :
    lazyExpansion table msg dst =ᵈ lazyExpansionWith table msg dst <$> expansionTape := by
  let staged : ProbComp ExpansionResult := do
    let z ← readWith table (b0Key msg dst) <$> ($ᵗ BindingDigest)
    let z' ← readWith z.2 (blockKey z.1.val 1 dst) <$> ($ᵗ BindingDigest)
    let z'' ← readWith z'.2 (blockKey (z.1.val ^^^ z'.1.val) 2 dst) <$> ($ᵗ BindingDigest)
    pure (some (output z'.1 z''.1), z''.2)
  have he : staged = lazyExpansionWith table msg dst <$> expansionTape := by
    simp only [staged, expansionTape, SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind,
      bind_map_left, map_bind, map_pure, lazyExpansionWith]
  rw [← he]
  unfold lazyExpansion expand
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind, map_pure]
  refine EvalDistEq.bind (rawRead_eq table (b0Key msg dst)) (fun z => ?_)
  refine EvalDistEq.bind (rawRead_eq z.2 (blockKey z.1.val 1 dst)) (fun z' => ?_)
  exact EvalDistEq.bind (rawRead_eq z'.2 (blockKey (z.1.val ^^^ z'.1.val) 2 dst)) (fun _ => EvalDistEq.rfl)

/-- The finite cover contains all raw answers already made available. -/
def Covers (keys : Finset ByteArray) (table : Cache) : Prop :=
  ∀ key, table key ≠ none → key ∈ keys

private theorem program_cover {table updated : Cache} {key : ByteArray} {value : BindingDigest}
    (keys : Finset ByteArray) (hc : Covers keys table) (h : program table key value = some updated) :
    Covers (insert key keys) updated := by
  intro k hk
  by_cases he : k = key
  · subst k
    exact Finset.mem_insert_self _ _
  · rw [program_other h he] at hk
    exact Finset.mem_insert_of_mem (hc k hk)

/-- A programmed step extends the cover by at most its three candidate raw keys. -/
theorem programmedWith_cover (table : Cache) (msg dst : ByteArray) (t : ExpansionTape)
    (keys : Finset ByteArray) (hc : Covers keys table) :
    ∃ seen : Finset ByteArray, seen.card ≤ keys.card + 3 ∧ Covers seen (programmedWith table msg dst t).2 := by
  cases hp : programExpansion table msg dst t.1 t.2.1 t.2.2 with
  | none => exact ⟨keys, Nat.le_add_right _ _, by simpa only [programmedWith, hp] using hc⟩
  | some updated =>
      obtain ⟨t0, h0, hrest⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.mp hrest
      let k0 := b0Key msg dst
      let k1 := blockKey t.1.val 1 dst
      let k2 := blockKey (t.1.val ^^^ t.2.1.val) 2 dst
      refine ⟨insert k2 (insert k1 (insert k0 keys)), ?_, ?_⟩
      · have hk0 := Finset.card_insert_le k0 keys
        have hk1 := Finset.card_insert_le k1 (insert k0 keys)
        have hk2 := Finset.card_insert_le k2 (insert k1 (insert k0 keys))
        omega
      · simpa only [programmedWith, hp] using
          program_cover _ (program_cover _ (program_cover _ hc h0) h1) h2

/-- A singleton bound gives a finite union bound on hits in a key cover. -/
theorem prEvent_hits_finset {A K : Type} [DecidableEq K]
    (draw : ProbComp A) (key : A → K) (keys : Finset K) (ε : ℝ≥0∞)
    (hkey : ∀ k, Pr{let x ← draw}[key x = k] ≤ ε) :
    Pr{let x ← draw}[key x ∈ keys] ≤ (keys.card : ℝ≥0∞) * ε := by
  induction keys using Finset.induction_on with
  | empty => simp
  | @insert k keys hk ih =>
      have hr := prEvent_or_le draw (fun x => key x = k) (fun x => key x ∈ keys)
      simp only [← Finset.mem_insert] at hr
      refine hr.trans ((add_le_add (hkey k) ih).trans_eq ?_)
      rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

private theorem uniformHits_finset (keys : Finset ByteArray) (key : BindingDigest → ByteArray)
    (hinj : Function.Injective key) :
    Pr{let x ← $ᵗ BindingDigest}[key x ∈ keys] ≤ (keys.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  apply prEvent_hits_finset
  intro k
  simpa only [BindingDigest, Nat.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    SampleableType.prEvent_uniformSample_apply_eq_le hinj k

/-- Each seeded block round has at most `m` cached corresponding seeds.
This bound allows arbitrary raw addresses, including prior XMD expansions. -/
theorem priorHit_bound (table : Cache) (msg dst : ByteArray) (keys : Finset ByteArray)
    (hcover : Covers keys table) (h0 : table (b0Key msg dst) = none) :
    Pr{let t ← expansionTape}[priorHit table msg dst t] ≤
      2 * (keys.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let firstHit : ExpansionTape → Prop := fun t => blockKey t.1.val 1 dst ∈ keys
  let secondHit : ExpansionTape → Prop := fun t => blockKey (t.1.val ^^^ t.2.1.val) 2 dst ∈ keys
  have hfirst : Pr{let t ← expansionTape}[firstHit t] ≤
      (keys.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    change Pr{let t ← $ᵗ (BindingDigest × (BindingDigest × BindingDigest))}[
      blockKey t.1.val 1 dst ∈ keys] ≤ _
    rw [SampleableType.prEvent_uniformSample_fst (β := BindingDigest × BindingDigest)
      (fun b : BindingDigest => blockKey b.val 1 dst ∈ keys)]
    exact uniformHits_finset _ _ (blockKey_digest_injective _ _)
  have hsecond : Pr{let t ← expansionTape}[secondHit t] ≤
      (keys.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    unfold expansionTape
    apply SampleableType.prEvent_uniformSample_prod_le_of_forall_snd
    intro blocks
    exact uniformHits_finset _ _ (blockKey_digest_xor_injective blocks.1 _)
  refine (prEvent_mono expansionTape _ (fun t => firstHit t ∨ secondHit t) (fun t ht => ?_)).trans ?_
  · rcases ht with hh | hh | hh
    · exact (hh h0).elim
    · exact Or.inl (hcover _ hh)
    · exact Or.inr (hcover _ hh)
  refine (prEvent_or_le expansionTape firstHit secondHit).trans ((add_le_add hfirst hsecond).trans_eq ?_)
  rw [two_mul, add_mul]

/-- A fresh b0 allows one uniform target XMD word to be programmed with
at most two digest-seeded raw table collisions. The result retains the table
for subsequent public SHA and XMD calls. -/
theorem lazyExpansion_programmed_tv (table : Cache) (msg dst : ByteArray) (keys : Finset ByteArray)
    (hcover : Covers keys table) (h0 : table (b0Key msg dst) = none) :
    letI : MeasurableSpace ExpansionResult := ⊤
    measureETVDist (lazyExpansion table msg dst) (programmedExpansion table msg dst) ≤
      2 * (keys.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace ExpansionResult := ⊤
  let : MeasurableSpace ExpansionTape := ⊤
  have he : measureETVDist (lazyExpansion table msg dst) (programmedExpansion table msg dst) =
      measureETVDist (lazyExpansionWith table msg dst <$> expansionTape)
        (programmedWith table msg dst <$> expansionTape) := by
    unfold measureETVDist programmedExpansion
    rw [(lazyExpansion_tape table msg dst).evalDist_eq]
  rw [he]
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  let bad : Set ExpansionTape := {t | priorHit table msg dst t}
  have hb := measureETVDist_bind_bind_le_of_bad expansionTape
    (fun t => pure (lazyExpansionWith table msg dst t)) (fun t => pure (programmedWith table msg dst t))
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete 0 ?_
  · have hmeasure : 𝒟[expansionTape] bad = Pr{let t ← expansionTape}[priorHit table msg dst t] :=
      (prEvent_eq_evalDist_of_discrete expansionTape (fun t => priorHit table msg dst t)).symm
    rw [hmeasure, zero_mul, add_zero] at hb
    exact hb.trans (priorHit_bound table msg dst keys hcover h0)
  · filter_upwards with t ht
    rw [expansion_agrees_of_no_hit table msg dst t ht, measureETVDist_self]

private def digestHalves : BindingDigest ≃ Prefix128 × Prefix128 :=
  (finCongr (show 2 ^ 256 = (2 ^ 128) * (2 ^ 128) by rw [← Nat.pow_add])).trans finProdFinEquiv.symm

private theorem output_halves (b1 b2 : BindingDigest) : output b1 b2 = (b1, (digestHalves b2).1) := by
  apply Prod.ext rfl
  apply Fin.ext
  rfl

private def tapeTarget : ExpansionTape ≃ Word48 × BindingDigest × Prefix128 where
  toFun t := (output t.2.1 t.2.2, t.1, (digestHalves t.2.2).2)
  invFun t := (t.2.1, t.1.1, digestHalves.symm (t.1.2, t.2.2))
  left_inv t := by simp [output_halves]
  right_inv t := by simp [output_halves]

/-- Program a supplied 48-byte word. Only the b0 digest and the omitted low
half of b2 are sampled privately. The returned state is the one raw SHA table. -/
noncomputable def programTarget (table : Cache) (msg dst : ByteArray) (target : Word48) :
    ProbComp ExpansionResult :=
  (fun r : BindingDigest × Prefix128 => programmedWith table msg dst (tapeTarget.symm (target, r))) <$>
    ($ᵗ (BindingDigest × Prefix128))

/-- The guarded programming experiment first selects an independent uniform 48-byte
word, then programs it using private b0 and the unobserved half of the second block. -/
theorem programmedExpansion_uniformTarget (table : Cache) (msg dst : ByteArray) :
    programmedExpansion table msg dst =ᵈ (($ᵗ Word48) >>= programTarget table msg dst) := by
  have h : (tapeTarget.symm <$> ($ᵗ (Word48 × BindingDigest × Prefix128))) =ᵈ expansionTape := by
    apply EvalDistEq.of_forall_prEvent_eq
    intro p
    simpa only [prEvent_map, expansionTape] using
      SampleableType.prEvent_uniformSample_equiv tapeTarget.symm p
  calc
    programmedExpansion table msg dst =ᵈ (programmedWith table msg dst ∘ tapeTarget.symm) <$>
        ($ᵗ (Word48 × BindingDigest × Prefix128)) := by
      simpa only [programmedExpansion, Functor.map_map, Function.comp_def] using
        (EvalDistEq.map h (programmedWith table msg dst)).symm
    _ =ᵈ ($ᵗ Word48) >>= programTarget table msg dst := by
      unfold programTarget
      simp only [Function.comp_def, SampleableType.uniformSample_prod_eq_bind,
        map_eq_bind_pure_comp, bind_assoc, pure_bind]
      exact EvalDistEq.rfl

/-- Successful programming returns the supplied word and a publicly consistent
raw table, regardless of which target the caller supplied. -/
theorem programTarget_success {table : Cache} {msg dst : ByteArray} {target : Word48}
    {result : ExpansionResult} (h : result ∈ support (programTarget table msg dst target))
    (hs : result.1 ≠ none) (fallback : BindingDigest) :
    result.1 = some target ∧ Extends table result.2 ∧
      fixedExpand (fun key => (result.2 key).getD fallback) msg dst = target := by
  rw [programTarget, support_map] at h
  obtain ⟨rand, _, rfl⟩ := h
  let t := tapeTarget.symm (target, rand)
  change (programmedWith table msg dst t).1 ≠ none at hs
  have he : output t.2.1 t.2.2 = target :=
    congrArg Prod.fst (tapeTarget.apply_symm_apply (target, rand))
  have hret : (programmedWith table msg dst t).1 = some target := by
    cases hp : programExpansion table msg dst t.1 t.2.1 t.2.2 with
    | none => exact (hs (by simp only [programmedWith, hp])).elim
    | some updated => simp only [programmedWith, hp, he]
  exact ⟨hret, programmedWith_recomputed hret fallback⟩

/-- The guarded operation uses the same three-cell cover bound for every selected target. -/
theorem programTarget_cover (table : Cache) (msg dst : ByteArray) (target : Word48)
    (keys : Finset ByteArray) (hc : Covers keys table) {result : ExpansionResult}
    (hr : result ∈ support (programTarget table msg dst target)) :
    ∃ seen : Finset ByteArray, seen.card ≤ keys.card + 3 ∧ Covers seen result.2 := by
  rw [programTarget, support_map] at hr
  obtain ⟨r, _, rfl⟩ := hr
  exact programmedWith_cover table msg dst (tapeTarget.symm (target, r)) keys hc

/-- The selected word and its raw table may be passed to any common continuation.
In particular, direct SHA queries and publicly recomputed XMD after the step can use that table. -/
theorem lazyExpansion_target_context_tv {A : Type} (table : Cache) (msg dst : ByteArray)
    (keys : Finset ByteArray) (hcover : Covers keys table) (h0 : table (b0Key msg dst) = none)
    (next : ExpansionResult → ProbComp A) :
    letI : MeasurableSpace A := ⊤
    measureETVDist (lazyExpansion table msg dst >>= next)
      ((($ᵗ Word48) >>= programTarget table msg dst) >>= next) ≤
      2 * (keys.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace ExpansionResult := ⊤
  have he := (programmedExpansion_uniformTarget table msg dst).bind_left next
  have htv := measureETVDist_bind_le (lazyExpansion table msg dst) (programmedExpansion table msg dst)
    next Measurable.of_discrete
  unfold measureETVDist at htv
  rw [he.evalDist_eq] at htv
  exact htv.trans (lazyExpansion_programmed_tv table msg dst keys hcover h0)

/-- Even a single known b0 entry makes an unrestricted fresh-target attempt
reject with probability `1 - 2⁻²⁵⁶`. Ordinary public XMD reads the entry. -/
theorem programmedExpansion_cachedB0_failure (msg dst : ByteArray) (old : BindingDigest) :
    let table : Cache := Function.update (fun _ => none) (b0Key msg dst) (some old)
    Pr{let z ← programmedExpansion table msg dst}[z.1 = none] = 1 - (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let table : Cache := Function.update (fun _ => none) (b0Key msg dst) (some old)
  change Pr{let z ← programmedWith table msg dst <$> expansionTape}[z.1 = none] =
    1 - (2 ^ 256 : ℝ≥0∞)⁻¹
  rw [prEvent_map]
  have he (t : ExpansionTape) : (programmedWith table msg dst t).1 = none ↔ t.1 ≠ old := by
    rw [programmedWith_failure_iff, programmingConflict]
    have h1 := (b0Key_ne_blockKey msg dst t.1.val 1).symm
    have h2 := (b0Key_ne_blockKey msg dst (t.1.val ^^^ t.2.1.val) 2).symm
    simp [table, h1, h2, ne_comm]
  rw [prEvent_congr expansionTape _ (fun t => t.1 ≠ old) he]
  unfold expansionTape
  rw [SampleableType.prEvent_uniformSample_fst (β := BindingDigest × BindingDigest)
    (fun b : BindingDigest => b ≠ old), prEvent_not_eq_one_sub]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, BindingDigest, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

end DeviceBinding.SharedShaXmd

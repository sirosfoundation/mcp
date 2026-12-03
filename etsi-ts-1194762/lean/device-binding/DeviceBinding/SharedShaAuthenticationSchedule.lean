-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaSchedule

/-! # Programming at raw SHA query boundaries

An adaptive client's next query is interpreted before deciding whether there
is a registered scalar expansion to program. In particular, a direct public
SHA query may allocate an expansion before the client's first XMD call.
-/

namespace DeviceBinding.SharedShaXmd

open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- Recognize the raw initial-block address of a registered SHA-256 expansion.
The quantitative comparison below is generic in this classifier. To identify
the eager run with ordinary public SHA, its classifications must be sound. -/
abbrev B0Classifier := ByteArray → Option (Fin 3 × ByteArray)

private def rawCost : Raw.Domain → Nat
  | .inl _ => 0
  | .inr _ => 1

private noncomputable def directStep (t : Raw.Domain) (table : Cache) :
    ProbComp (Option (Raw.Range t) × Cache) :=
  (fun z => (some z.1, z.2)) <$> runPublic (liftM (Raw.query t)) table

private noncomputable def readExpanded (key : ByteArray) (z : ExpansionResult) :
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
      | some (slot, text) =>
          let dst := mixedScalarDST slot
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

private theorem directStep_cover (t : Raw.Domain) (table : Cache) (keys : Finset ByteArray)
    (hc : Covers keys table) {z : Option (Raw.Range t) × Cache}
    (hz : z ∈ support (directStep t table)) :
    ∃ seen : Finset ByteArray, seen.card ≤ keys.card + rawCost t ∧
      Covers seen z.2 := by
  rw [directStep, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hq : IsQueryBoundP (liftM (Raw.query t) : OracleComp Raw (Raw.Range t)) (· matches .inr _)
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
          let dst := mixedScalarDST site.1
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
      obtain ⟨slot, text⟩ := site
      by_cases hf : table (b0Key text (mixedScalarDST slot)) = none
      · simpa [authenticationShaStep, hclass, hf, stageLoss] using
          lazyExpansion_target_context_tv table text (mixedScalarDST slot) keys hc hf (readExpanded key)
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
    (q limit : Nat) (hq : IsQueryBoundP P (· matches .inr _) q) (table : Cache)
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
            have hbudget : IsQueryBoundP (next a) (· matches .inr _) (q - rawCost t) := by
              cases t with
              | inl n => simpa [rawCost] using hq.2 a
              | inr key => simpa [rawCost] using hq.2 a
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
    (P : OracleComp Raw Out) (q : Nat) (hq : IsQueryBoundP P (· matches .inr _) q)
    (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table) (win : Out → Prop) :
    Pr{let z ← runAuthenticationSha classify false P table}[∃ out, z.1 = some out ∧ win out] ≤
      Pr{let z ← runAuthenticationSha classify true P table}[∃ out, z.1 = some out ∧ win out] +
        (q : ℝ≥0∞) * stageLoss (keys.card + 4 * q) 0 := by
  let : MeasurableSpace (Option Out × Cache) := ⊤
  exact (prEvent_le_prEvent_add_measureETVDist _ _ _ Measurable.of_discrete).trans
    (add_le_add le_rfl (runAuthenticationSha_tv_bound classify P q _ hq table keys hc le_rfl))

end DeviceBinding.SharedShaXmd

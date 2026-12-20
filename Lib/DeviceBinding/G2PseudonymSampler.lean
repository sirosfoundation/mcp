-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2ScalarSlots

/-! # The 48-octet pseudonym mask sampler -/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding.AcceptedTranscript.G2

set_option exponentiation.threshold 1024

private theorem residueFibre (centre : FieldWord) :
    Pr{let w ← $ᵗ FieldWord}[bbsScalarView w = bbsScalarView centre] ≤
      (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount := by
  rw [SampleableType.prEvent_uniformSample]
  have bound : ((Finset.univ.filter fun w : FieldWord => bbsScalarView w = bbsScalarView centre).card : ℝ≥0∞)
      ≤ (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) := by
    exact_mod_cast wordModulo_fibre_le bbsScalarOrder centre
  have count : Fintype.card FieldWord = fieldWordCount := Fintype.card_fin _
  rw [count]
  exact ENNReal.div_le_div_right bound _

private abbrev MaskRemainder (k : Nat) := FieldWord × (Fin k → FieldWord × FieldWord)

private def wideMaskOf {k : Nat} (head : FieldWord) (rest : MaskRemainder k) :
    Pseudonym.Openings BLSScalar (k + 1) :=
  Fin.cons (scalarAnswer head, scalarAnswer rest.1)
    (fun i => (scalarAnswer (rest.2 i).1, scalarAnswer (rest.2 i).2))

/-- Each mask comes from a distinct independent 48-octet word. The first message mask is
    sampled independently of the remaining message masks and all opening masks. -/
noncomputable def pseudonymWideMask (k : Nat) [SampleableType (MaskRemainder k)] :
    ProbComp (Pseudonym.Openings BLSScalar (k + 1)) := do
  let rest ← $ᵗ MaskRemainder k
  (fun head => wideMaskOf head rest) <$> ($ᵗ FieldWord : ProbComp _)

private def maskWordsEquiv (k : Nat) : MaskRemainder k × FieldWord ≃ (Fin (k + 1) → FieldWord × FieldWord) where
  toFun v := Fin.cons (v.2, v.1.1) v.1.2
  invFun v := (((v 0).2, fun i => v i.succ), (v 0).1)
  left_inv v := by simp
  right_inv v := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simp
    · simp

/-- The registered sampler draws a table of independent word pairs. The split
    constant coefficient in the implementation preserves that full table law. -/
theorem pseudonymWideMask_words (k : Nat) :
    pseudonymWideMask k =ᵈ ((fun word (i : Fin (k + 1)) =>
      (scalarAnswer (word i).1, scalarAnswer (word i).2)) <$> ($ᵗ (Fin (k + 1) → FieldWord × FieldWord))) := by
  let E := maskWordsEquiv k
  let reduce (word : Fin (k + 1) → FieldWord × FieldWord) (i : Fin (k + 1)) :=
    (scalarAnswer (word i).1, scalarAnswer (word i).2)
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective E.bijective).map reduce
  rw [← comp_map, SampleableType.uniformSample_prod_eq_bind, map_bind] at law
  unfold pseudonymWideMask
  refine (EvalDistEq.bind_right ($ᵗ MaskRemainder k) fun rest => ?_).trans law
  rw [map_bind]
  simp only [map_eq_bind_pure_comp, Function.comp_apply, pure_bind]
  refine EvalDistEq.bind_right ($ᵗ FieldWord) fun head => ?_
  have point : wideMaskOf head rest = reduce (E (rest, head)) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i
    · rfl
    · simp [wideMaskOf, reduce, E, maskWordsEquiv]
  change (pure (wideMaskOf head rest) : ProbComp _) =ᵈ _
  rw [point]

variable {coreCount k : Nat} (cfg : PolynomialPseudonymPortConfig coreCount (k + 1))
variable (pg : Socket.PedGens BlsG1) (s : PolynomialPseudonymPortStatement (k + 1))

private theorem firstResidue_unique (scopeNonzero : cfg.scopePoint ≠ 0) (rest : MaskRemainder k)
    (a b : FieldWord) (ha : (Pseudonym.representation pg (cfg.native s) (wideMaskOf a rest)).2 = 0)
    (hb : (Pseudonym.representation pg (cfg.native s) (wideMaskOf b rest)).2 = 0) :
    bbsScalarView a = bbsScalarView b := by
  change (∑ i, (wideMaskOf a rest i).1 • (cfg.native s).bases i) = 0 at ha
  change (∑ i, (wideMaskOf b rest i).1 • (cfg.native s).bases i) = 0 at hb
  rw [Fin.sum_univ_succ] at ha hb
  simp only [wideMaskOf, Fin.cons_zero, Fin.cons_succ, Pseudonym.Statement.bases, Fin.val_zero, pow_zero,
    one_smul] at ha hb
  have first : scalarAnswer a • cfg.scopePoint = scalarAnswer b • cfg.scopePoint :=
    add_right_cancel (ha.trans hb.symm)
  exact (scalarAnswer_val a).symm.trans
    ((congrArg ZMod.val (smul_left_injective BLSScalar scopeNonzero first)).trans (scalarAnswer_val b))

/-- At every fixed choice of remaining masks, the identity test picks at most one residue of the
    first message mask. This uses the constant polynomial coefficient, whose scope weight is one. -/
private theorem maskFibre (scopeNonzero : cfg.scopePoint ≠ 0) (rest : MaskRemainder k) :
    Pr{let a ← $ᵗ FieldWord}[(Pseudonym.representation pg (cfg.native s) (wideMaskOf a rest)).2 = 0] ≤
      (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount := by
  classical
  by_cases existsAbort : ∃ a : FieldWord, (Pseudonym.representation pg (cfg.native s) (wideMaskOf a rest)).2 = 0
  · obtain ⟨centre, hCentre⟩ := existsAbort
    exact (prEvent_mono _ _ _ (fun a h => firstResidue_unique cfg pg s scopeNonzero rest a centre h hCentre)).trans
      (residueFibre centre)
  · have zero := (prEvent_congr ($ᵗ FieldWord)
      (fun a => (Pseudonym.representation pg (cfg.native s) (wideMaskOf a rest)).2 = 0) (fun _ => False)
      (fun a => ⟨fun h => existsAbort ⟨a, h⟩, False.elim⟩)).trans (prEvent_false _)
    rw [zero]
    exact zero_le

variable {Device : Type} [SampleableType Device]
variable [SampleableType (MaskRemainder k)]

/-- For the independent 48-octet mask sampler and a nonidentity scope point, the PM slot's
    pre-query abort probability is bounded by the maximum mass of one scalar residue, in any
    prefix of the shared mixed-challenge oracle. -/
theorem pseudonym_wide_abort_le (scopeNonzero : cfg.scopePoint ≠ 0)
    (opening : Pseudonym.Openings BLSScalar (k + 1))
    (cache : Socket.Cache CanonicalFourSlot.Key (FieldWord × Device)) :
    Pr{let z ← (pseudonymFromSampler cfg pg s opening (pseudonymWideMask k)).run cache}[z.1 = none] ≤
      (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount := by
  rw [pseudonymFromSampler_abort]
  unfold pseudonymWideMask
  apply prEvent_bind_le_of_forall_le
  intro rest
  rw [prEvent_map]
  exact maskFibre cfg pg s scopeNonzero rest


section GeneralCount

/-- The mask sampler at the registered coefficient count. A valid PM statement has a positive
    count, so its wallet uses the branch with the independently sampled constant coefficient. -/
noncomputable def registeredPseudonymWideMask : (count : Nat) → ProbComp (Pseudonym.Openings BLSScalar count)
  | 0 => pure Fin.elim0
  | count + 1 => pseudonymWideMask count

variable {count : Nat}

/-- The profile sampler's bound applies directly to any admitted registered PM slot. -/
theorem registeredPseudonymWideMask_abort_le
    (cfg : PolynomialPseudonymPortConfig coreCount count) (pg : Socket.PedGens BlsG1)
    (s : PolynomialPseudonymPortStatement count) (opening : Pseudonym.Openings BLSScalar count)
    (hw : Pseudonym.ValidWitness pg (cfg.native s) opening)
    (cache : Socket.Cache CanonicalFourSlot.Key (FieldWord × Device)) :
    Pr{let z ← (pseudonymFromSampler cfg pg s opening (registeredPseudonymWideMask count)).run cache}[z.1 = none] ≤
      (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount := by
  cases count with
  | zero => exact (Nat.not_succ_le_zero _ hw.1.1).elim
  | succ count => exact pseudonym_wide_abort_le cfg pg s hw.1.2.2.1 opening cache

end GeneralCount

end DeviceBinding.AcceptedTranscript.G2

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaProgramming
import DeviceBinding.MixedLayout
import DeviceBinding.MixedChallenge

/-! # Public raw SHA prefixes and the registered XMD scalar slots -/

namespace DeviceBinding.SharedShaXmd

open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- The stateful lazy table execution. Raw queries and public XMD use this same execution. -/
noncomputable def runPublic {A : Type} (P : OracleComp Raw A) (table : Cache) : ProbComp (A × Cache) :=
  (simulateQ (Signing.Table.impl (fun _ => $ᵗ BindingDigest)) P).run table

private def extendCover (t : Nat ⊕ ByteArray) (keys : Finset ByteArray) : Finset ByteArray :=
  match t with | .inl _ => keys | .inr k => insert k keys

private theorem raw_step_cover (t : Nat ⊕ ByteArray) (table : Cache) (keys : Finset ByteArray)
    (hc : Covers keys table) (r : Raw.Range t × Cache)
    (hr : r ∈ support ((Signing.Table.impl (fun _ => $ᵗ BindingDigest) t).run table)) :
    Covers (extendCover t keys) r.2 := by
  cases t with
  | inl n =>
      change r ∈ support ((fun a => (a, table)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))) at hr
      rw [support_map] at hr
      obtain ⟨_, _, rfl⟩ := hr
      exact hc
  | inr k =>
      cases hs : table k with
      | some a =>
          have he : r = (a, table) := by
            simpa [Signing.Table.impl, StateT.run, hs] using hr
          subst r
          exact fun b h => Finset.mem_insert_of_mem (hc b h)
      | none =>
          have hr' : r ∈ support ((fun b : BindingDigest => (b, Function.update table k (some b))) <$>
            ($ᵗ BindingDigest)) := by
            simp only [Signing.Table.impl, StateT.run, hs] at hr
            exact hr
          rw [support_map] at hr'
          obtain ⟨a, _, rfl⟩ := hr'
          intro b hb
          by_cases h : b = k
          · subst b
            exact Finset.mem_insert_self _ _
          · change Function.update table k (some a) b ≠ none at hb
            rw [Function.update_of_ne h] at hb
            exact Finset.mem_insert_of_mem (hc b hb)

/-- The actual public prefix produces a cover of size at most the initial cover plus
the number of queries to raw SHA. Public XMD expands to three such queries. -/
theorem runPublic_cover {A : Type} (P : OracleComp Raw A) (table : Cache) (keys : Finset ByteArray)
    (hc : Covers keys table) (q : ℕ) (hq : IsQueryBoundP P (· matches .inr _) q)
    (z : A × Cache) (hz : z ∈ support (runPublic P table)) :
    ∃ seen : Finset ByteArray, seen.card ≤ keys.card + q ∧ Covers seen z.2 := by
  induction P using OracleComp.inductionOn generalizing table keys q z with
  | pure a =>
      simp only [runPublic, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨keys, Nat.le_add_right _ _, hc⟩
  | query_bind t next ih =>
      rw [isQueryBoundP_query_bind_iff] at hq
      simp only [runPublic, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨r, hr, hz⟩ := hz
      have hb := raw_step_cover t table keys hc r hr
      obtain ⟨seen, hseen, hcovers⟩ := ih r.1 r.2 (extendCover t keys) hb _ (hq.2 r.1) z hz
      refine ⟨seen, hseen.trans ?_, hcovers⟩
      cases t with
      | inl n => simp [extendCover]
      | inr k =>
          have hqpos : 0 < q := hq.1.resolve_left (by simp)
          simp only [extendCover, ite_true]
          have hk := Finset.card_insert_le k keys
          omega

/-- The public XMD routine fits a budget of three raw read requests. -/
theorem expand_queryBound (msg dst : ByteArray) :
    IsQueryBoundP (expand msg dst) (· matches .inr _) 3 := by
  simp [expand, raw, isQueryBoundP_query_bind_iff]

/-- After an adaptive raw SHA prefix, selecting and programming one uniform
XMD target costs the probability that the prefix already queried its b0 address,
plus a seeded-round loss on the branch where b0 is fresh. -/
theorem publicPrefix_target_tv {A : Type} (P : OracleComp Raw ByteArray) (table : Cache)
    (keys : Finset ByteArray) (hcover : Covers keys table) (q : ℕ)
    (hq : IsQueryBoundP P (· matches .inr _) q) (dst : ByteArray)
    (next : ByteArray → ExpansionResult → ProbComp A) :
    letI : MeasurableSpace A := ⊤
    let prefixRun := runPublic P table
    measureETVDist
      (prefixRun >>= fun z => lazyExpansion z.2 z.1 dst >>= next z.1)
      (prefixRun >>= fun z => (($ᵗ Word48) >>= programTarget z.2 z.1 dst) >>= next z.1) ≤
      Pr{let z ← prefixRun}[z.2 (b0Key z.1 dst) ≠ none] +
        (2 * ((keys.card + q : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) *
          Pr{let z ← prefixRun}[z.2 (b0Key z.1 dst) = none] := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (ByteArray × Cache) := ⊤
  let prefixRun := runPublic P table
  let bad : Set (ByteArray × Cache) := {z | z.2 (b0Key z.1 dst) ≠ none}
  let ε := 2 * ((keys.card + q : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹
  have hstep := measureETVDist_bind_bind_le_of_bad prefixRun
    (fun z => lazyExpansion z.2 z.1 dst >>= next z.1)
    (fun z => (($ᵗ Word48) >>= programTarget z.2 z.1 dst) >>= next z.1)
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete ε ?_
  · have hb : 𝒟[prefixRun] bad = Pr{let z ← prefixRun}[z.2 (b0Key z.1 dst) ≠ none] :=
      (prEvent_eq_evalDist_of_discrete prefixRun _).symm
    have hg : 𝒟[prefixRun] badᶜ = Pr{let z ← prefixRun}[z.2 (b0Key z.1 dst) = none] := by
      rw [prEvent_eq_evalDist_of_discrete]
      congr 1
      ext z
      exact not_ne_iff
    simpa only [hb, hg] using hstep
  · apply ae_evalDist_of_forall_mem_support
    intro z hz hfresh
    change ¬ z.2 (b0Key z.1 dst) ≠ none at hfresh
    obtain ⟨seen, hm, hc⟩ := runPublic_cover P table keys hcover q hq z hz
    refine (lazyExpansion_target_context_tv z.2 z.1 dst seen hc (not_ne_iff.mp hfresh) (next z.1)).trans ?_
    dsimp only [ε]
    have hcard : (seen.card : ℝ≥0∞) ≤ ((keys.card + q : ℕ) : ℝ≥0∞) := by exact_mod_cast hm
    exact mul_le_mul' (mul_le_mul' le_rfl hcard) le_rfl

abbrev PublicAddressAnswer := Nat ⊕ BindingDigest

/-- The three registered scalar slots compute public XMD and then reduce to
BLS scalars. The binding slot calculates a direct digest on the same table. -/
def evalPublicAddress : PresentationHashAddress → OracleComp Raw PublicAddressAnswer
  | .hashToScalar dst text => (Sum.inl ∘ bbsScalarView) <$> nativeExpand text dst
  | .sha256 text => Sum.inr <$> raw text

theorem evalPublicAddress_registered_scalar (i : Fin 3) (text : ByteArray) :
    evalPublicAddress (mixedAddress i.castSucc text) =
      (Sum.inl ∘ bbsScalarView ∘ toFieldWord) <$> expand text (mixedScalarDST i) := by
  rw [mixedAddress_scalar]
  simp only [evalPublicAddress, nativeExpand, Functor.map_map, Function.comp_def]

theorem evalPublicAddress_device (text : ByteArray) :
    evalPublicAddress (mixedAddress 3 text) = Sum.inr <$> raw text := rfl

private def projectScalar (z : ExpansionResult) : Option PublicAddressAnswer × Cache :=
  (z.1.map (Sum.inl ∘ bbsScalarView ∘ toFieldWord), z.2)

/-- Retain the actual answer of the selected registered scalar slot and its shared raw table. -/
noncomputable def lazyRegisteredScalar (table : Cache) (i : Fin 3) (text : ByteArray) :
    ProbComp (Option PublicAddressAnswer × Cache) :=
  (fun z => (some z.1, z.2)) <$> runPublic (evalPublicAddress (mixedAddress i.castSucc text)) table

private theorem lazyRegisteredScalar_eq (table : Cache) (i : Fin 3) (text : ByteArray) :
    lazyRegisteredScalar table i text = projectScalar <$> lazyExpansion table text (mixedScalarDST i) := by
  rw [lazyRegisteredScalar, evalPublicAddress_registered_scalar]
  simp only [runPublic, simulateQ_map, StateT.run_map, lazyExpansion, Functor.map_map, Function.comp_def]
  rfl

/-- Program one registered scalar challenge after an adaptive public prefix.
The target is a uniform XMD word projected by the actual scalar reduction. Direct
raw queries and subsequent recomputation use the table returned by the step. -/
theorem registeredScalar_publicPrefix_tv {A : Type} (P : OracleComp Raw ByteArray) (table : Cache)
    (keys : Finset ByteArray) (hcover : Covers keys table) (q : ℕ)
    (hq : IsQueryBoundP P (· matches .inr _) q) (i : Fin 3)
    (next : ByteArray → (Option PublicAddressAnswer × Cache) → ProbComp A) :
    letI : MeasurableSpace A := ⊤
    let prefixRun := runPublic P table
    let dst := mixedScalarDST i
    measureETVDist
      (prefixRun >>= fun z => lazyRegisteredScalar z.2 i z.1 >>= next z.1)
      (prefixRun >>= fun z =>
        (projectScalar <$> (($ᵗ Word48) >>= programTarget z.2 z.1 dst)) >>= next z.1) ≤
      Pr{let z ← prefixRun}[z.2 (b0Key z.1 dst) ≠ none] +
        (2 * ((keys.card + q : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) *
          Pr{let z ← prefixRun}[z.2 (b0Key z.1 dst) = none] := by
  simpa only [lazyRegisteredScalar_eq, bind_map_left] using
    publicPrefix_target_tv P table keys hcover q hq (mixedScalarDST i)
      (fun text z => next text (projectScalar z))

end DeviceBinding.SharedShaXmd

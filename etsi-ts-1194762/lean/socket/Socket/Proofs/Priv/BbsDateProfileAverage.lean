-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateFresh
import Socket.Proofs.Priv.BbsDateCompleteness

/-! # Averaged completeness of the two-entry holder -/

open OracleComp OracleSpec ENNReal

namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)]
  [SampleableType (Nonzero G)] [DecidableEq (Address F G G₂ u n)]

/-- Fix the accepted commitment, leaving the full BBS retries and the date proof unchanged. -/
noncomputable abbrev honestAt (P : Parameters F G G₂ u n) (p : Nonzero G) : Honest (setting P) :=
  { honestRaw P with sampleOpn := fun _ => pure p }

omit [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
private theorem date_returns (s : DateRange.Statement F G n) (w : DateRange.Witness F n)
    (σ : Cache (Address F G G₂ u n) F) (z : Option (DateRange.Proof F G n) × Cache (Address F G G₂ u n) F)
    (hz : z ∈ support ((simulateQ roImpl ((DateRange.entry).prove (dateHash (G₂ := G₂) (u := u)) s w)).run σ)) :
    z.1.isSome := by
  change z ∈ support ((simulateQ roImpl ((DateRange.entry).fsRun (dateHash (G₂ := G₂) (u := u)) s w 1)).run σ) at hz
  rw [run_fsRun_succ DateRange.entry (dateHash (G₂ := G₂) (u := u)) s w 0 σ] at hz
  simp only [DateRange.entry, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    at hz
  obtain ⟨_, ⟨_, _, _, _, rfl⟩, hz⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  rfl

omit [Field F] [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)]
  [SampleableType (Nonzero G)] [DecidableEq (Address F G G₂ u n)] in
theorem assemble_pair (p : Nonzero G) (b : Option (BbsDate.Proof F G u))
    (d : Option (DateRange.Proof F G n)) :
    (allSome (β := fun i => Proofs F G u n i) (Fin.cons b (Fin.cons d (fun i => i.elim0)))).map
      (fun z => (p, z 0, z 1)) = (do let b ← b; let d ← d; pure (p, b, d)) := by
  cases b with
  | none =>
    unfold allSome
    split
    · rename_i h; have h0 := h 0; contradiction
    · rfl
  | some b =>
    cases d with
    | none =>
      unfold allSome
      split
      · rename_i h; have h1 := h 1; contradiction
      · rfl
    | some d =>
      unfold allSome
      split
      · rfl
      · rename_i h
        refine (h fun i => Fin.cases rfl (fun j => ?_) i).elim
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rfl

/-- With an accepted commitment, the date entry never adds a failure. The overall average
failure under an initially empty ROM is bounded by the first BBS attempt. -/
theorem presentAt_fresh_abort_le (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    (hw : ValidCredential P cred) (p : Nonzero G) :
    Pr{let z ← (simulateQ roImpl ((honestAt P p).present () cred)).run (fun _ => none)}[z.1 = none] ≤
      ((u + 8 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
  let s := P.core.withCommitment p
  let w := cred.core.withOpening (opening P cred p)
  let core := (simulateQ roImpl (rawProve (bbsHash (n := n)) s w)).run (fun _ => none)
  have hp : p ∈ support ((honest P).sampleOpn cred) := by simp [support_uniformSample]
  have hrel : Related s w := (BbsDate.relatedCheck_iff _ _).mp (honestValid P cred hw p hp 0)
  refine le_trans ?_ (rawProve_fresh_abort_le s w hrel (bbsHash (n := n)))
  simp only [Honest.present, simulateQ_bind, StateT.run_bind, roImpl_liftComp,
    map_pure, bind_assoc, pure_bind, seqDep, simulateQ_pure, StateT.run_pure]
  let next (b : Option (BbsDate.Proof F G u) × Cache (Address F G G₂ u n) F) :
      ProbComp (Option (Output F G u n) × Cache (Address F G G₂ u n) F) := do
    let d ← (simulateQ roImpl (DateRange.entry.prove (dateHash (G₂ := G₂) (u := u))
      (rangeStmt P p) ⟨cred.bits, opening P cred p⟩)).run b.2
    pure ((allSome (β := fun i => Proofs F G u n i) (Fin.cons b.1 (Fin.cons d.1 fun i => i.elim0))).map
      (fun z => (p, z 0, z 1)), d.2)
  change Pr{let z ← core >>= next}[z.1 = none] ≤ Pr{let z ← core}[z.1 = none]
  rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite core (fun z => z.1 = none)]
  refine tsum_le_tsum fun z => ?_
  rcases z with ⟨_ | b, σ⟩
  · simp only [ite_true]
    exact mul_le_of_le_one_right' (prEvent_le_one _)
  · simp only [Option.some_ne_none, ite_false, le_zero_iff]
    suffices h : Pr{let z ← next (some b, σ)}[z.1 = none] = 0 by rw [h, mul_zero]
    refine (prEvent_eq_zero_iff _ _).mpr ?_
    intro z hz
    unfold next at hz
    obtain ⟨d, hd, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst z
    have hsome := date_returns _ _ _ d hd
    cases h : d.1 with
    | none => simp [h] at hsome
    | some π =>
      intro hbad
      exact Option.some_ne_none _ ((assemble_pair p (some b) (some π)).symm.trans hbad)

open Classical in
/-- The opening stage before conditioning on an accepted commitment. -/
noncomputable def openingRun (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    (σ : Cache (Address F G G₂ u n) F) :
    ProbComp (Option (Output F G u n) × Cache (Address F G G₂ u n) F) := do
  let o ← $ᵗ F
  let C := cred.core.msg P.core.index • P.core.Y₀ + o • P.core.Y₁
  if hC : C ≠ 0 then
    (simulateQ roImpl ((honestAt P ⟨C, hC⟩).present () cred)).run σ
  else pure (none, σ)

/-- The opening and presentation against an initially empty cache. -/
noncomputable abbrev freshOpeningRun (P : Parameters F G G₂ u n) (cred : Credential F G u n) :=
  openingRun P cred (fun _ => none)

/-- With an independently uniform commitment opening and an initially empty ROM, averaged
failure is bounded by the identity-opening event plus the first BBS attempt. -/
theorem freshOpeningRun_abort_le (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    (hw : ValidCredential P cred) :
    Pr{let z ← freshOpeningRun P cred}[z.1 = none] ≤
      ((u + 9 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
  classical
  let C : F → G := fun o => cred.core.msg P.core.index • P.core.Y₀ + o • P.core.Y₁
  let B := ((u + 8 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹
  let K (o : F) : ProbComp (Option (Output F G u n) × Cache (Address F G G₂ u n) F) :=
    if h : C o ≠ 0 then
      (simulateQ roImpl ((honestAt P ⟨C o, h⟩).present () cred)).run (fun _ => none)
    else pure (none, fun _ => none)
  have hi : Function.Injective C := fun a b h =>
    (P.core.cyclic ⟨_, P.Y₁_nonzero⟩).injective (add_left_cancel h)
  change Pr{let z ← ($ᵗ F) >>= K}[z.1 = none] ≤ _
  calc
    _ ≤ Pr{let o ← $ᵗ F}[C o = 0] + B := by
      let h : F → ℝ≥0∞ := fun o => if C o = 0 then 1 else B
      have hb (o : F) : Pr{let z ← K o}[z.1 = none] ≤ h o := by
        by_cases ho : C o = 0
        · simp [K, h, ho]
        · simpa [K, h, ho, B] using presentAt_fresh_abort_le P cred hw ⟨C o, ho⟩
      rw [prEvent_bind_eq_tsum]
      calc
        _ ≤ ∑' o, Pr{let x ← $ᵗ F}[x = o] *
            ((if C o = 0 then 1 else 0) + B) := by
          refine tsum_le_tsum fun o => mul_le_mul' le_rfl ((hb o).trans ?_)
          by_cases ho : C o = 0 <;> simp [h, ho]
        _ ≤ _ := by
          simp only [mul_add, tsum_add]
          have he : (∑' o, Pr{let x ← $ᵗ F}[x = o] * if C o = 0 then 1 else 0) =
              Pr{let o ← $ᵗ F}[C o = 0] := by
            rw [prEvent_eq_tsum_ite ($ᵗ F) (fun o => C o = 0)]
            exact tsum_congr fun o => by by_cases ho : C o = 0 <;> simp [ho]
          rw [he, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    _ ≤ _ := by
      refine (add_le_add (SampleableType.prEvent_uniformSample_apply_eq_le hi 0) le_rfl).trans ?_
      apply le_of_eq
      simp only [B, show u + 9 = 1 + (u + 8) by omega]
      simp [Nat.cast_add, add_mul]

end Socket.BbsDate.Profile

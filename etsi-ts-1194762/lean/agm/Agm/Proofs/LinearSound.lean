-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Statements
import Agm.Proofs.EvalV

/-!
# P1.2 Lemma L1 and L2 for linear forms (`linFormSound`)

For a linear form `L` (Maurer's form with prover-chosen bases):
- `badBound`: the bad set has at most one element (L1's bookkeeping; the content of L1 is
  `inSpan_of_two`, used inside `extractSound`);
- `inSpan_of_two`: two distinct challenges that both put `T̂ + c·X̂` in the span of the
  explained columns put `X̂` in it (the one-bad-value argument);
- `extractSound` (L2): outside the bad set, `extract` returns a witness of `M w = X`, or the
  nonzero residual of the representation-level verifier equation as an explicit relation;
- `secondSound`: `z + (c′ − c)·w` at a good `c′` is a transcript pair with the same first
  message;
- `linFormSound`: the statement `linFormSoundStatement L`.
-/

namespace Agm

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
variable {Stmt Proof Commit : Type} {fs : CompactFS Stmt Proof Commit F}

namespace LinForm

variable (L : LinForm F G fs)

/-- At most one bad challenge per query. -/
theorem badBound : L.toAlgInst.BadBound := by
  intro B s t E
  show (L.bad s E).card ≤ 1
  unfold LinForm.bad
  split_ifs <;> simp

/-- **The one-bad-value argument**: if `c ≠ c′` both put `r + c·x` in the span, `x` is in it. -/
theorem inSpan_of_two {s : Stmt} {E : List (List F)} {r x : Fin (L.rows s) → ℕ → F} {c c' : F}
    (hne : c ≠ c') (h1 : L.InSpan s E fun j => r j + c • x j)
    (h2 : L.InSpan s E fun j => r j + c' • x j) : L.InSpan s E x := by
  obtain ⟨z1, hz1⟩ := h1
  obtain ⟨z2, hz2⟩ := h2
  have hcc : c - c' ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨fun l => (c - c')⁻¹ * (z1 l - z2 l), fun j => ?_⟩
  have e1 : (∑ l, z1 l • L.baseRep s E j l) = r j + c • x j := hz1 j
  have e2 : (∑ l, z2 l • L.baseRep s E j l) = r j + c' • x j := hz2 j
  have hsub : (∑ l, (z1 l - z2 l) • L.baseRep s E j l) = (c - c') • x j := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [e1, e2, add_sub_add_left_eq_sub]
  calc (∑ l, ((c - c')⁻¹ * (z1 l - z2 l)) • L.baseRep s E j l)
      = (c - c')⁻¹ • ∑ l, (z1 l - z2 l) • L.baseRep s E j l := by
        rw [Finset.smul_sum]; simp only [mul_smul]
    _ = (c - c')⁻¹ • ((c - c') • x j) := by rw [hsub]
    _ = x j := by rw [smul_smul, inv_mul_cancel₀ hcc, one_smul]

/-- The group-level rows of a proof that passes the checks. -/
theorem row_firstMsg (hV : L.Verifier) (hRA : L.RowAssemble) {s : Stmt} {π : Proof}
    (hc : fs.checks s π = true) (j : Fin (L.rows s)) :
    L.row s (fs.firstMsg s π) j = (∑ l, L.resp s π l • L.base s (L.carry s π) j l) -
      fs.chal s π • L.target s (L.carry s π) j := by
  rw [hV s π hc, hRA]

/-- **Lemma L2 (extraction)** for a linear form. -/
theorem extractSound (hV : L.Verifier) (hRA : L.RowAssemble) (hR : L.RepSound) :
    L.toAlgInst.ExtractSound := by
  intro B s t E π hE hc ht hbad
  subst ht
  obtain ⟨hb, htg, hrow, hsupp⟩ := hR B s π E hc hE
  show Sum.elim (fun w => L.Rel s π w) (fun v => IsRelation B v) (L.extract B s E π)
  unfold LinForm.extract
  by_cases hX : L.InSpan s E (L.targetRep s E)
  · -- a solution of `M̂ w = X̂` is a witness
    rw [dite_eq_left hX]
    intro j
    have hw := congrArg (fun u => evalV u B) (Classical.choose_spec hX j)
    simp only [evalV_sum, evalV_smul, hb, htg] at hw
    exact hw
  · rw [dite_eq_right hX]
    by_cases hres : ∃ j, L.residual s E π j ≠ 0
    · -- a nonzero residual is an explicit relation
      rw [dite_eq_left hres]
      apply isRelation_toList
      · obtain ⟨k, hk⟩ := Function.ne_iff.mp (Classical.choose_spec hres)
        refine ⟨k, ?_, hk⟩
        by_contra hlt
        obtain ⟨h1, h2, h3⟩ := hsupp k (Nat.le_of_not_lt hlt)
        apply hk
        simp [LinForm.residual, h1, h2, h3]
      · simp only [LinForm.residual, evalV_sub, evalV_sum, evalV_smul, hrow, hb, htg,
          L.row_firstMsg hV hRA hc, sub_self]
    · -- all residuals vanish: the challenge is the bad one, a contradiction
      exfalso
      push Not at hres
      have hin : L.InSpan s E fun j => L.rowRep s E j + fs.chal s π • L.targetRep s E j := by
        refine ⟨L.resp s π, fun j => ?_⟩
        have h := sub_eq_zero.mp (hres j)
        show _ = L.rowRep s E j + fs.chal s π • L.targetRep s E j
        rw [h, sub_add_cancel]
      have hh : ∃ c, (L.InSpan s E fun j => L.rowRep s E j + c • L.targetRep s E j) ∧
          ¬ L.InSpan s E (L.targetRep s E) := ⟨_, hin, hX⟩
      have hbad' : fs.chal s π ∉ L.bad s E := hbad
      unfold LinForm.bad at hbad'
      rw [dite_eq_left hh, Finset.mem_singleton] at hbad'
      exact hX (L.inSpan_of_two hbad' hin (Classical.choose_spec hh).1)

/-- **Second transcripts** for a linear form. -/
theorem secondSound (hV : L.Verifier) (hResp : L.Respond) (hS : L.SecondExists) :
    L.toAlgInst.SecondSound := by
  intro s π w hw hc
  show fs.TranscriptPair s π (L.second s π w)
  have hh := hS s π w hw hc
  unfold LinForm.second
  rw [dite_eq_left hh]
  obtain ⟨hne, hc2⟩ := Classical.choose_spec hh
  obtain ⟨hcarry, hresp, hchal⟩ := hResp s π (Classical.choose hh)
    (fun l => L.resp s π l + (Classical.choose hh - fs.chal s π) * w l) hc
  refine ⟨hc, hc2, ?_, ?_⟩
  · rw [hV s π hc, hV _ _ hc2, hcarry, hresp, hchal]
    congr 1
    funext j
    have hwj : (∑ l, w l • L.base s (L.carry s π) j l) = L.target s (L.carry s π) j := hw j
    have hsum : (∑ l, (L.resp s π l + (Classical.choose hh - fs.chal s π) * w l) •
        L.base s (L.carry s π) j l) = (∑ l, L.resp s π l • L.base s (L.carry s π) j l) +
          (Classical.choose hh - fs.chal s π) • ∑ l, w l • L.base s (L.carry s π) j l := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [add_smul, mul_smul]
    rw [hsum, hwj, sub_smul]
    abel
  · rw [hchal]
    exact Ne.symm hne

end LinForm

/-- **Lemma L1 and L2 for linear forms** (`linFormSoundStatement`). -/
theorem linFormSound (L : LinForm F G fs) : linFormSoundStatement L :=
  fun hV hResp hRA hR hS =>
    ⟨⟨L.badBound, L.extractSound hV hRA hR, L.secondSound hV hResp hS⟩, rfl⟩

end Agm

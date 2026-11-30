-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.Verify

/-!
# P2.5 Soundness of one run outside the bad events

`run_sound`: after the prover phase ends in a state with `Inv` and no bad challenge, and the
verifier's loop accepts the output `o` without its bad event (`VBad`: the fresh challenge at the
first occurrence of an uncached input equals that proof's challenge), the result has witnesses
for all `m` proofs or an explicit relation.
-/

namespace Agm

open OracleComp OracleSpec Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}
variable [DecidableEq F] [DecidableEq H] [DecidableEq G]

/-- The verifier's bad event for the output `o`: at the first occurrence of an input that the
prover never queried, the fresh challenge is that proof's challenge. -/
def VBad (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type} (st : GState F G H σ)
    (o : Out) (ω : Fin m → F) : Prop :=
  ∃ j, st.cache (A.S.hashOf j o, A.groupsOf (A.S.hashOf j o)) = none ∧
    (∀ j', j' < j → A.S.hashOf j' o ≠ A.S.hashOf j o) ∧
    ω j = (A.S.fs j).chal (A.S.stmt j o) (A.S.proof j o)

omit [SampleableType F] [DecidableEq H] [DecidableEq G] in
/-- Acceptance gives every proof's checks and its challenge equation. -/
theorem accepts_proof (A : AlgStarSetting F G m Stmt Proof Commit H Out) (o : Out)
    (ω : Fin m → F) (h : A.S.accepts o ω = true) (i : Fin m) :
    (A.S.fs i).checks (A.S.stmt i o) (A.S.proof i o) = true ∧
      (A.S.fs i).chal (A.S.stmt i o) (A.S.proof i o) = ω i := by
  simp only [StarSetting.accepts, CompactFS.accepts, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h.2 i

omit [SampleableType F] [DecidableEq H] [DecidableEq G] in
/-- An uncached input has a first occurrence among the proofs, which is uncached too. -/
theorem vBad_of_uncached (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type}
    (st : GState F G H σ) (o : Out) (ω : Fin m → F) (hacc : A.S.accepts o ω = true) (i : Fin m)
    (hi : st.cache (A.S.hashOf i o, A.groupsOf (A.S.hashOf i o)) = none) : VBad A st o ω := by
  classical
  let S := Finset.univ.filter fun j => A.S.hashOf j o = A.S.hashOf i o
  have hS : S.Nonempty := ⟨i, by simp [S]⟩
  have hj : A.S.hashOf (S.min' hS) o = A.S.hashOf i o := (Finset.mem_filter.mp (S.min'_mem hS)).2
  refine ⟨S.min' hS, by rw [hj]; exact hi, fun j' hj' he => ?_,
    (accepts_proof A o ω hacc _).2.symm⟩
  exact absurd (S.min'_le j' (by simp [S, he, hj])) (not_le.mpr hj')

/-- One proof of an accepted output, outside both bad events: the recorded extraction is a
witness of its relation, or a relation among the received elements. -/
theorem extract_ok (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (hS : ∀ i, (A.inst i).ExtractSound) {σ : Type} (st st' : GState F G H σ) (hst : Inv A st)
    (hnb : ¬ StBad A st) (o : Out) (ω : Fin m → F)
    (hl : (ω, st') ∈ support ((loop A fun i => A.S.hashOf i o).run st))
    (hacc : A.S.accepts o ω = true) (hvb : ¬ VBad A st o ω) (i : Fin m) :
    ∃ x, extractAt A st' o i = some x ∧
      Sum.elim (fun w => (A.inst i).rel _ (A.S.proof i o) w) (fun v => IsRelation st'.basis v) x := by
  obtain ⟨hb, hp, -, hc⟩ := loop_spec A m _ st ω st' hl
  obtain ⟨e, he, hec⟩ := hc i
  obtain ⟨hck, hch⟩ := accepts_proof A o ω hacc i
  have hste : st.cache (A.S.hashOf i o, A.groupsOf (A.S.hashOf i o)) = some e := by
    cases hstc : st.cache (A.S.hashOf i o, A.groupsOf (A.S.hashOf i o)) with
    | none => exact absurd (vBad_of_uncached A st o ω hacc i hstc) hvb
    | some e0 =>
        have h0 := hp _ e0 hstc
        rw [he] at h0
        rw [Option.some.injEq] at h0
        rw [h0]
  obtain ⟨c, expl⟩ := e
  cases expl with
  | none =>
      have := hst.wf _ _ hste rfl
      simp at this
  | some En =>
      obtain ⟨E, n⟩ := En
      have hinv := hst.expl _ _ (E, n) hste rfl
      have hg := A.groupsOf_hashIn i (A.S.stmt i o)
        ((A.S.fs i).firstMsg (A.S.stmt i o) (A.S.proof i o))
      have hnotbad : (A.S.fs i).chal (A.S.stmt i o) (A.S.proof i o) ∉
          (A.inst i).bad (st.basis.take n) (A.S.stmt i o)
            ((A.S.fs i).firstMsg (A.S.stmt i o) (A.S.proof i o)) E := by
        intro hmem
        apply hnb
        refine ⟨_, _, (E, n), hste, rfl, ?_⟩
        have hcc : c = (A.S.fs i).chal (A.S.stmt i o) (A.S.proof i o) := by
          rw [hch]; exact hec
        rw [hcc]
        exact A.bad_sub i _ _ _ _ hmem
      have hext := hS i (st.basis.take n) (A.S.stmt i o)
        ((A.S.fs i).firstMsg (A.S.stmt i o) (A.S.proof i o)) E (A.S.proof i o)
        (by rw [← hg]; exact hinv.2) hck rfl hnotbad
      refine ⟨(A.inst i).extract (st.basis.take n) (A.S.stmt i o)
          ((A.S.fs i).firstMsg (A.S.stmt i o) (A.S.proof i o)) E (A.S.proof i o),
        by simp only [extractAt, he, hb], ?_⟩
      rcases hx : (A.inst i).extract (st.basis.take n) (A.S.stmt i o)
          ((A.S.fs i).firstMsg (A.S.stmt i o) (A.S.proof i o)) E (A.S.proof i o) with w | v
      · rw [hx] at hext
        exact hext
      · rw [hx] at hext
        rw [hb]
        exact isRelation_of_take _ _ _ hext

/-- **Soundness of one run**: witnesses for all proofs, or an explicit relation. -/
theorem run_sound (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (hS : ∀ i, (A.inst i).ExtractSound) {σ : Type} (st st' : GState F G H σ) (hst : Inv A st)
    (hnb : ¬ StBad A st) (o : Out) (ω : Fin m → F)
    (hl : (ω, st') ∈ support ((loop A fun i => A.S.hashOf i o).run st))
    (hacc : A.S.accepts o ω = true) (hvb : ¬ VBad A st o ω) :
    AllWitnesses A ⟨A.S.accepts o ω, o, st'.basis, fun i => extractAt A st' o i⟩ ∨
      HasRelation A ⟨A.S.accepts o ω, o, st'.basis, fun i => extractAt A st' o i⟩ := by
  by_cases hall : ∀ i, ∃ w, extractAt A st' o i = some (.inl w) ∧
      (A.inst i).rel _ (A.S.proof i o) w
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨x, hx, hxs⟩ := extract_ok A hS st st' hst hnb o ω hl hacc hvb i
    cases x with
    | inl w => exact absurd hxs (hi w hx)
    | inr v =>
        unfold HasRelation
        cases hr : relOf A ⟨A.S.accepts o ω, o, st'.basis, fun i => extractAt A st' o i⟩ with
        | some v' => exact ⟨v', rfl⟩
        | none =>
            unfold relOf at hr
            rw [List.findSome?_eq_none_iff] at hr
            have h0 := hr i (List.mem_finRange i)
            simp only [Sum.elim_inr] at hxs
            simp only [hx, ite_eq_left hxs] at h0
            exact absurd h0 (Option.some_ne_none v)

end Agm

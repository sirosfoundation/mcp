-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.PosRun.Bound
import Star.PosRun.Tape
import VCVio.CryptoFoundations.Rewinding.Eager

/-!
# 2.7 Prefix: frozen-coin reruns agree up to the fork position

`lockstep`: two runs of the tape-fused positional run from one state, whose fresh answers agree
below `j`, and in which no coin draws a new tape entry, have the same fresh inputs at positions
`0, …, j`. Up to the `j`-th fresh query they are the same computation: coins read the same tape
entries, cached answers agree, and the fresh answers before the `j`-th agree. The `j`-th fresh
input is fixed before its answer is drawn, and the log only grows.

`eagerTable_hashOf_eq` (the form Phase 4's soundness uses): in every table `F` of the eager table
of `posRun` under `Rewinding.fixedTape`, if challenge vectors `c` and `c'` agree below `j` and
proof `i` sits at position `j` in both `F c` and `F c'`, then the two outputs have the same hash
input for proof `i`; by `hashIn_inj`, the same statement and first message
(`eagerTable_stmt_firstMsg_eq`). The tables are settled (`eagerTable_settled`): every rerun reads
existing tape entries only, so the hypothesis of `lockstep` holds.
-/

open OracleComp OracleSpec Rewinding

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [Inhabited Chal]

/-- **Lockstep.** Two tape-fused runs from one state, with fresh answers agreeing below `j` and
no new tape entry drawn by the first, log the same fresh inputs at every position `k ≤ j`. -/
theorem lockstep {n : ℕ} {c c' : Fin n → Chal} {j : ℕ}
    (hcc : ∀ t < j, posAnswer c t = posAnswer c' t) (w : FixedTape.tapeSpec.QueryCache)
    {β : Type} (pv : OracleComp (VSpec H Chal) β) :
    ∀ st : FState H Chal × TapeState, st.1.2 = st.1.1.2.length → st.2.1 = w →
    (∀ z ∈ support ((simulateQ (tapeFusedImpl c) pv).run st), z.2.2.1 = w) →
    ∀ z ∈ support ((simulateQ (tapeFusedImpl c) pv).run st),
    ∀ z' ∈ support ((simulateQ (tapeFusedImpl c') pv).run st),
    ∀ k ≤ j, ∀ (hk : k < z.2.1.1.2.length) (hk' : k < z'.2.1.1.2.length),
      z.2.1.1.2[k] = z'.2.1.1.2[k] := by
  induction pv using OracleComp.inductionOn with
  | pure a =>
    intro st _ _ _ z hz z' hz' k _ hk hk'
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz hz'
    subst hz; subst hz'; rfl
  | query_bind t f ih =>
    intro st hcnt hw hset z hz z' hz' k hkj hk hk'
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz hz'
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨y', hy', hz'⟩ := hz'
    have hsety : ∀ x ∈ support ((simulateQ (tapeFusedImpl c) (f y.1)).run y.2),
        x.2.2.1 = w := fun x hx => by
      refine hset x ?_
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
      exact ⟨y, hy, hx⟩
    rcases st with ⟨s, w', cur⟩
    obtain rfl : w' = w := hw
    simp only at hcnt
    rcases t with kk | mc
    · -- a coin: in a settled run it reads an existing tape entry, the same for both runs
      rw [tapeFused_inl_run, support_map, FixedTape.answer_run, Set.mem_image] at hy hy'
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨p', hp', rfl⟩ := hy'
      rw [support_map, Set.mem_image] at hp hp'
      obtain ⟨r, hr, rfl⟩ := hp
      obtain ⟨r', hr', rfl⟩ := hp'
      rw [randomOracle.run_eq] at hr hr'
      cases hwk : w' (kk, cur kk) with
      | some u =>
        rw [hwk, support_pure, Set.mem_singleton_iff] at hr hr'
        subst hr; subst hr'
        exact ih _ _ (by simpa using hcnt) (by rfl) hsety z hz z' hz' k hkj hk hk'
      | none =>
        exfalso
        rw [hwk, support_bind, Set.mem_iUnion₂] at hr
        obtain ⟨u, -, hr⟩ := hr
        rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        obtain ⟨x, hx⟩ := support_nonempty ((simulateQ (tapeFusedImpl c) (f u)).run
          (s, w'.cacheQuery (kk, cur kk) u, FixedTape.advance cur kk))
        have hle := OracleComp.simulateQ_run_preservesInv (tapeFusedImpl c) _
          (tapeFused_tapeGrows c (w'.cacheQuery (kk, cur kk) u)) _ _ le_rfl x hx
        have hx' := hsety x hx
        rw [hx'] at hle
        have := hle (QueryCache.cacheQuery_self w' (kk, cur kk) u)
        rw [hwk] at this
        cases this
    · -- a random-oracle query
      rw [tapeFused_inr_run, support_map, Set.mem_image] at hy hy'
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨p', hp', rfl⟩ := hy'
      cases hcache : s.1.1 mc with
      | some v =>
        rw [fusedImpl_inr_run_some c mc s hcache, support_pure, Set.mem_singleton_iff] at hp
        rw [fusedImpl_inr_run_some c' mc s hcache, support_pure, Set.mem_singleton_iff] at hp'
        subst hp; subst hp'
        exact ih _ _ (by simpa using hcnt) (by rfl) hsety z hz z' hz' k hkj hk hk'
      | none =>
        rw [fusedImpl_inr_run_none c mc s hcache, support_pure, Set.mem_singleton_iff] at hp
        rw [fusedImpl_inr_run_none c' mc s hcache, support_pure, Set.mem_singleton_iff] at hp'
        subst hp; subst hp'
        by_cases htj : s.2 < j
        · rw [← hcc s.2 htj] at hz'
          exact ih _ _ (by simp [hcnt]) (by rfl) hsety z hz z' hz' k hkj hk hk'
        · -- the inputs up to position `j` are already logged, and logs only grow
          have hpre := OracleComp.simulateQ_run_preservesInv (tapeFusedImpl c) _
            (tapeFused_logPrefix c (s.1.2 ++ [mc])) _ _ (List.prefix_refl _) z hz
          have hpre' := OracleComp.simulateQ_run_preservesInv (tapeFusedImpl c') _
            (tapeFused_logPrefix c' (s.1.2 ++ [mc])) _ _ (List.prefix_refl _) z' hz'
          have hkl : k < (s.1.2 ++ [mc]).length := by simp; omega
          rw [← hpre.getElem hkl, ← hpre'.getElem hkl]

section eager

variable [Fintype Chal]

/-- In every table of the eager table, the reruns are settled in one tape `w`: the tape-fused run
of `c` from `w` returns `F c` and ends in `w`. -/
theorem eagerTable_run_facts (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    {F : (Fin (q + m) → Chal) → RunOut m q Out}
    (hF : F ∈ support (Rewinding.fixedTape.eagerTable (posRun S P q))) :
    ∃ w : FixedTape.tapeSpec.QueryCache, ∀ c : Fin (q + m) → Chal,
      ∀ y ∈ support ((simulateQ (tapeFusedImpl c) (proveVerify S P)).run
        ((((∅, []), 0) : FState H Chal), (w, fun _ => 0))),
        runOut S q (y.1, y.2.1.1) = F c ∧ y.2.2.1 = w := by
  obtain ⟨w, hw⟩ : ∃ w : FixedTape.tapeSpec.QueryCache, ∀ c,
      (Rewinding.fixedTape.runWorld (posRun S P q) c).run w = pure (F c, w) :=
    Rewinding.fixedTape.eagerTable_settled (posRun S P q) hF
  refine ⟨w, fun c y hy => ?_⟩
  have h := hw c
  change (fun z => (z.1, z.2.1)) <$>
    (simulateQ FixedTape.answer (posRun S P q c)).run (w, fun _ => 0) =
      (pure (F c, w) : ProbComp (RunOut m q Out × FixedTape.tapeSpec.QueryCache)) at h
  rw [posRun_eq, simulateQ_map, StateT.run_map, tapeFused_compose, Functor.map_map,
    Functor.map_map] at h
  have h2 := congrArg support h
  rw [support_map, support_pure] at h2
  have hmem := h2 ▸ Set.mem_image_of_mem _ hy
  simpa using hmem

/-- **Prefix.** In every table `F` of the eager table of `posRun` under the fixed-tape policy: if
`c` and `c'` agree below `j` and proof `i` sits at position `j` in both `F c` and `F c'`, the two
outputs have the same hash input for proof `i`. -/
theorem eagerTable_hashOf_eq (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    {F : (Fin (q + m) → Chal) → RunOut m q Out}
    (hF : F ∈ support (Rewinding.fixedTape.eagerTable (posRun S P q)))
    {c c' : Fin (q + m) → Chal} {j : Fin (q + m)} (hcc : ∀ k, k < j → c k = c' k) {i : Fin m}
    (hi : (F c).idx i = some j) (hi' : (F c').idx i = some j) :
    S.hashOf i (F c).out = S.hashOf i (F c').out := by
  obtain ⟨w, hw⟩ := eagerTable_run_facts S P q hF
  obtain ⟨y, hy⟩ := support_nonempty ((simulateQ (tapeFusedImpl c) (proveVerify S P)).run
    ((((∅, []), 0) : FState H Chal), (w, fun _ => 0)))
  obtain ⟨y', hy'⟩ := support_nonempty ((simulateQ (tapeFusedImpl c') (proveVerify S P)).run
    ((((∅, []), 0) : FState H Chal), (w, fun _ => 0)))
  obtain ⟨hFy, -⟩ := hw c y hy
  obtain ⟨hFy', -⟩ := hw c' y' hy'
  rw [← hFy] at hi ⊢
  rw [← hFy'] at hi' ⊢
  have h1 : posIdx y.2.1.1.2 (S.hashOf i y.1.1) = some j := hi
  have h2 : posIdx y'.2.1.1.2 (S.hashOf i y'.1.1) = some j := hi'
  obtain ⟨hj, hlog⟩ := posIdx_eq_some h1
  obtain ⟨hj', hlog'⟩ := posIdx_eq_some h2
  have hcc' : ∀ t < (j : ℕ), posAnswer c t = posAnswer c' t := fun t ht => by
    have htn : t < q + m := lt_trans ht j.isLt
    simp [posAnswer, htn, hcc ⟨t, htn⟩ ht]
  have := lockstep hcc' w (proveVerify S P) _ rfl rfl (fun z hz => (hw c z hz).2)
    y hy y' hy' j le_rfl hj hj'
  rw [hlog, hlog'] at this
  exact (Prod.mk.inj this).2

/-- **Prefix, for soundness.** Under the hypotheses of `eagerTable_hashOf_eq`, proof `i` of
`F c` and of `F c'` has the same statement and the same first message. -/
theorem eagerTable_stmt_firstMsg_eq (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    {F : (Fin (q + m) → Chal) → RunOut m q Out}
    (hF : F ∈ support (Rewinding.fixedTape.eagerTable (posRun S P q)))
    {c c' : Fin (q + m) → Chal} {j : Fin (q + m)} (hcc : ∀ k, k < j → c k = c' k) {i : Fin m}
    (hi : (F c).idx i = some j) (hi' : (F c').idx i = some j) :
    S.stmt i (F c).out = S.stmt i (F c').out ∧
      (S.fs i).firstMsg (S.stmt i (F c).out) (S.proof i (F c).out) =
        (S.fs i).firstMsg (S.stmt i (F c').out) (S.proof i (F c').out) :=
  S.hashIn_inj i _ _ _ _ (eagerTable_hashOf_eq S P q hF hcc hi hi')

end eager

end Star

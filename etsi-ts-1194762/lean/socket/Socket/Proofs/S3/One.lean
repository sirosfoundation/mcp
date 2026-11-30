-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S3.Mix
import Socket.Statements.S3Tree

/-!
# P2.4 (S3) One presentation from any oracle state

**`onePres`**: from any cache with at most `n` answered points, the presentations of the two
credentials of an admissible pair are within `Σ_i b_i(n + Q_p)` (`0` for perfect proofs).

The presentation draws fresh openings, then runs the provers in order on the public data
(`present_run`). For two openings with the same public data, the provers' statements agree and
both witness vectors are valid (`AdmValid`); the hybrid over the proofs (`tv_seqDep`) swaps one
witness at a time with each proof's privacy hypothesis **for its statement**, whatever the key
the adversary chose (no honest key generation is used). The openings differ, but the public data
has the same distribution (`AdmHiding`), so the mixtures are within the same bound (`tv_mix`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {m : ℕ} {PStmt PProof : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

/-- The provers on public data `pb` with witnesses `w`, from cache `σ`. -/
def proversRun (h : HonestT m PStmt PProof H Chal Out) (pb : h.Pub) (w : (i : Fin m) → h.Wit i)
    (σ : Cache H Chal) :
    ProbComp (((i : Fin m) → Option (PProof i)) × Cache H Chal) :=
  (simulateQ roImpl (seqDep (β := fun i => Option (PProof i)) fun i =>
    h.prover i (h.stmt i pb) (w i))).run σ

omit [DecidableEq Chal] in
theorem present_run (h : HonestT m PStmt PProof H Chal Out) (req : h.Req) (c : h.Cred)
    (σ : Cache H Chal) :
    (simulateQ roImpl (h.present req c)).run σ = h.sampleOpn c >>= fun o =>
      (fun z => ((allSome z.1).map (h.assemble (h.pub req c o)), z.2)) <$>
        proversRun h (h.pub req c o) (fun i => h.wit i c o) σ := by
  simp only [HonestT.present, proversRun, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, roImpl_liftComp, bind_map_left]
  refine bind_congr fun o => ?_
  rw [map_eq_bind_pure_comp]
  rfl

omit [DecidableEq Chal] in
/-- The step of one proof: its privacy hypothesis. -/
theorem priv_step {St Wt Pf : Type} (rel : St → Wt → Prop) (pr : Prover H Chal St Wt Pf)
    (k : PrivKind) (hk : k.Holds rel pr) (s : St) (w w' : Wt) (hw : rel s w) (hw' : rel s w')
    (N : ℕ) (σ : Cache H Chal) (hσ : CacheSize σ N) :
    letI : MeasurableSpace (Option Pf × Cache H Chal) := ⊤
    measureETVDist ((simulateQ roImpl (pr s w)).run σ) ((simulateQ roImpl (pr s w')).run σ) ≤
      k.bound N := by
  let : MeasurableSpace (Option Pf × Cache H Chal) := ⊤
  cases k with
  | perfect =>
    have e := hk s w w' hw hw' σ
    simp only [PrivKind.bound]
    rw [measureETVDist_congr e EvalDistEq.rfl, measureETVDist_self]
  | stat δ β => exact hk s w w' hw hw' σ N hσ

omit [DecidableEq Chal] in
/-- **One presentation from any oracle state.** -/
theorem onePres (h : HonestT m PStmt PProof H Chal Out)
    (Adm : h.Req → h.Cred → h.Cred → Prop) (priv : Fin m → PrivKind)
    (Qp : ℕ) (hpriv : ∀ i, (priv i).Holds (h.rel i) (h.prover i))
    (hval : ∀ req c₀ c₁, Adm req c₀ c₁ → h.Valid req c₀ ∧ h.Valid req c₁)
    (hhid : ∀ req c₀ c₁, Adm req c₀ c₁ →
      (h.pub req c₀ <$> h.sampleOpn c₀) =ᵈ (h.pub req c₁ <$> h.sampleOpn c₁))
    (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)
    (req : h.Req) (c₀ c₁ : h.Cred) (hadm : Adm req c₀ c₁) (σ : Cache H Chal) (n : ℕ)
    (hσ : CacheSize σ n) :
    letI : MeasurableSpace (Option Out × Cache H Chal) := ⊤
    measureETVDist ((simulateQ roImpl (h.present req c₀)).run σ)
      ((simulateQ roImpl (h.present req c₁)).run σ) ≤ ∑ i, (priv i).bound (n + Qp) := by
  let : MeasurableSpace (Option Out × Cache H Chal) := ⊤
  let : MeasurableSpace (((i : Fin m) → Option (PProof i)) × Cache H Chal) := ⊤
  rw [present_run, present_run]
  refine tv_mix _ _ (h.pub req c₀) (h.pub req c₁) (hhid req c₀ c₁ hadm) _ _ _
    fun x hx y hy hxy => ?_
  rw [hxy]
  refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ?_
  refine tv_seqDep (fun σ' => CacheSize σ' (n + Qp)) _ _ _ (fun i σ' hσ' => ?_) σ ?_
  · refine priv_step (h.rel i) (h.prover i) (priv i) (hpriv i) _ _ _ ?_ ?_ _ σ' hσ'
    · rw [← hxy]; exact (hval req c₀ c₁ hadm).1 x hx i
    · exact (hval req c₀ c₁ hadm).2 y hy i
  · refine prefGood_of_final _ _ σ fun z hz => ?_
    have hmem : ((allSome z.1).map (h.assemble (h.pub req c₁ y)), z.2) ∈
        support ((simulateQ roImpl (h.present req c₁)).run σ) := by
      rw [present_run]
      simp only [mem_support_bind_iff, support_map, Set.mem_image]
      exact ⟨y, hy, z, hz, rfl⟩
    exact roImpl_size _ Qp n σ (hQ req c₁) hσ _ hmem

end Socket

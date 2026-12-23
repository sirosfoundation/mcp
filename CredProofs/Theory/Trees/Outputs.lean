import CredProofs.Theory.Trees.Witness
import CredProofs.Theory.Trees.Selection
import CredProofs.Theory.Trees.WitnessLaw

/-! App. D.C. Soundness of every output of the named tree extractor. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open CredProofs.Model.Trees.Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

omit [SampleableType Chal] in
/-- At every occupied slot the witness belongs to the centre run. -/
theorem layout_good_of_node (S : StarSetting M Stmt Proof Commit H Chal Out)
    (Pv : OracleComp (ProverSpec H Chal) Out) {q : ℕ}
    {F : (Fin (q + M) → Chal) → RunOut M q Out}
    (hF : F ∈ support (fixedTape.eagerTable (posRun S Pv q))) {ℓ : ℕ} {c : Fin (q + M) → Chal}
    (hacc : accRun S c (F c) = true) (lp : LayoutProof M Chal Out)
    (hc : lp.Consistent S) (hb : lp.Bounded ℓ) {f : List ℕ → RunOut M q Out}
    (hv : NodeValid F lp.rounds (fun i z => z.idx i) (verRun S) lp.rounds c f) :
    lp.Good S (F c).out (treeWit S lp f) := by
  cases lp with
  | tree μ rnd ts A Q Pre tf stmtOf proofOf =>
    exact tree_good_of_node S Pv hF rnd ts A Q Pre tf stmtOf proofOf hc hb hv
  | pair i κ =>
    obtain ⟨j, hj, f0, sel, hg, -, hlen, hall, -⟩ := hv
    obtain ⟨⟨x, g⟩, rfl⟩ := List.length_eq_one_iff.mp (show sel.length = 1 from hlen)
    obtain ⟨hne, hcomp, hidx, hvg⟩ := hall (x,g) (by simp)
    let cc := Function.update c j x
    have hrun : f [1] = F cc := by rw [hg]; exact hvg.1 []
    obtain ⟨j', hj', hcheck⟩ := leafOK_round hvg.2 (List.mem_cons_self (a := _) (l := []))
    change (F cc).idx i = some j' at hj'
    have hpos : j' = j := Option.some.inj (hj'.symm.trans hidx)
    rw [hpos] at hcheck
    have hsel : SelOK S F c i j (x, F cc) := by
      refine ⟨hne, rfl, hidx, ?_⟩
      simpa [cc] using hcheck
    change (F c).idx i = some j at hj
    have hbase : verRun S i (F c) (c j) = true := by
      obtain ⟨j', he, hv'⟩ := accRun_hT S F c hacc i
      rw [hj] at he
      cases he
      exact hv'
    obtain ⟨hst, hfm⟩ := sel_stmt_firstMsg S Pv hF hj hsel
    obtain ⟨hx, -, -, hver⟩ := hsel
    change CompatPair (S.fs i) κ (S.stmt i (F c).out) (S.proof i (F c).out)
      (S.proof i (f [1]).out)
    rw [hrun]
    simp only [verRun, CompactFS.accepts, Bool.and_eq_true, decide_eq_true_eq] at hbase hver
    rw [← hst] at hver hfm
    refine ⟨⟨hbase.1, hver.1, hfm, by rw [hbase.2, hver.2]; exact Ne.symm hx⟩, ?_⟩
    rw [hbase.2, hver.2]
    exact hcomp

section table

variable {Chal α : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
  {P n : ℕ} (T : (Fin P → Chal) → α) (rs : Fin n → List (RoundData M Chal))
  (acc : (Fin P → Chal) → α → Bool) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- Acceptance of the centre and validity of all returned subtrees. -/
theorem treeCoreM_shape {z : Option ((Fin P → Chal) × α × (Fin n → List ℕ → α)) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (treeCoreM rs acc idx ver)).run 0))
    {c : Fin P → Chal} {b : α} {fs : Fin n → List ℕ → α} (h : z.1 = some (c, b, fs)) :
    b = T c ∧ acc c (T c) = true ∧ ∀ t, NodeValid T (rs t) idx ver (rs t) c (fs t) := by
  rw [run_treeCoreM, mem_support_bind_iff] at hz
  obtain ⟨c', -, hz⟩ := hz
  split_ifs at hz with hacc
  · rw [support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    cases hy1 : y.1 with
    | none => simp [hy1] at h
    | some fs' =>
      simp only [hy1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨rfl, hacc, fun t => ?_⟩
      obtain ⟨s, z, hz, he⟩ := untilFail_sound T _ 1 hy fs' hy1 t
      exact node_valid T _ idx ver _ _ s z hz _ he
  · rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    cases h

end table

variable (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ} (Lay : TreeLayout M Chal Out n)

/-- Read out the centre and the witnesses, preserving the lookup count. -/
def treeMOut {q : ℕ} :
    Option ((Fin (q + M) → Chal) × RunOut M q Out × (Fin n → List ℕ → RunOut M q Out)) × ℕ →
      Option (Out × ((t : Fin n) → (Lay.proof t).Wit S)) × ℕ :=
  fun z => (z.1.map fun r => (r.2.1.out, fun t => treeWit S (Lay.proof t) (r.2.2 t)), z.2)

noncomputable def treeMRun (q : ℕ) (F : (Fin (q + M) → Chal) → RunOut M q Out) :=
  (simulateQ (coins (S := ℕ) + counted F)
    (treeCoreM (fun t => (Lay.proof t).rounds) (accRun S) (fun i r => r.idx i) (verRun S))).run 0

/-- Fixed-tape reruns of the named extractor are distributed as a single eager table. -/
theorem treeExtractor_evalDistEq (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    fixedTape.attempt (posRun S Pv q) (treeExtractor S Lay q) =ᵈ (do
      let F ← fixedTape.eagerTable (posRun S Pv q)
      treeMOut S Lay <$> treeMRun S Lay q F) := by
  have h := ResetPolicy.attempt_eagerTable fixedTape (posRun S Pv q) (treeExtractor S Lay q)
  have hr (F : (Fin (q + M) → Chal) → RunOut M q Out) :
      (simulateQ (coins (S := ℕ) + counted F) (treeExtractor S Lay q)).run 0 =
        treeMOut S Lay <$> treeMRun S Lay q F := by
    rw [treeExtractor, simulateQ_map, StateT.run_map]
    rfl
  simp only [hr] at h
  exact h

/-- Output soundness for mixed pair and multi-round tree slots. -/
theorem treeExtractorSound (ℓ : ℕ) : treeExtractorSoundStatement S Lay ℓ := by
  intro hc hb q Pv o ws k hr
  rw [support_eq_of_evalDistEq (treeExtractor_evalDistEq S Lay Pv q), mem_support_bind_iff] at hr
  obtain ⟨F, hF, hr⟩ := hr
  rw [support_map, Set.mem_image] at hr
  obtain ⟨z, hz, heq⟩ := hr
  have h1 := congrArg Prod.fst heq
  cases hz1 : z.1 with
  | none => simp [treeMOut, hz1] at h1
  | some y =>
    obtain ⟨c, b, fs⟩ := y
    simp only [treeMOut, hz1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, hacc, hnodes⟩ := treeCoreM_shape F _ (accRun S) (fun i r => r.idx i)
      (verRun S) hz hz1
    exact ⟨accRun_ok S hacc, fun t => layout_good_of_node S Pv hF hacc _ (hc t) (hb t) (hnodes t)⟩

end Socket

end CredProofs.Model.Trees

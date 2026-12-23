import CredProofs.Theory.Trees.Children

/-! App. D.C. The witness produced by a multi-round tree node. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding

namespace Socket

open CredProofs.Model.Trees.Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal]
variable (S : StarSetting M Stmt Proof Commit H Chal Out) (Pv : OracleComp (ProverSpec H Chal) Out)
  {q : ℕ} {F : (Fin (q + M) → Chal) → RunOut M q Out}
  (hF : F ∈ support (fixedTape.eagerTable (posRun S Pv q))) {μ : ℕ}
  (rnd : Fin μ → Fin M) (ts : TreeSlot μ Chal) (A Q : Type) (Pre : Fin μ → Type)
  (tf : TreeFS μ A Q Chal Pre) (stmtOf : Out → A) (proofOf : Out → Q)
local notation "lp" => LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf

include hF in
/-- The selected paths form an edge-coherent transcript tree, with the original proof at the
all-zero path. -/
theorem tree_good_of_node {ℓ : ℕ} (hcons : (lp).Consistent S) (hb : (lp).Bounded ℓ)
    {c : Fin (q + M) → Chal} {f : List ℕ → RunOut M q Out}
    (hv : NodeValid F (lp).rounds (fun i z => z.idx i) (verRun S) (lp).rounds c f) :
    (lp).Good S (F c).out (treeWit S (lp) f) := by
  let path (p : (r : Fin μ) → Fin (ts.arity r)) := List.ofFn fun r => (p r : ℕ)
  let o (p : (r : Fin μ) → Fin (ts.arity r)) := (f (path p)).out
  have hst (p) : stmtOf (o p) = stmtOf (F c).out :=
    (tree_rel S Pv hF rnd ts A Q Pre tf stmtOf proofOf hcons _ 0 c f rfl hv (path p)).1
  change TranscriptTree tf ts (stmtOf (F c).out) (fun p => proofOf (o p)) ∧
    ∃ p, proofOf (o p) = proofOf (F c).out
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p
    rw [← hst p]
    obtain ⟨cc, he, hc⟩ := tree_leaf S rnd ts A Q Pre tf stmtOf proofOf (m := 0) hv (path p)
      (by simp [path])
    change tf.checks (stmtOf (f (path p)).out) (proofOf (f (path p)).out) = true
    rw [he]
    exact (leaf_round S rnd ts A Q Pre tf stmtOf proofOf hcons hc ⟨0, hb.1⟩).choose_spec.2.1
  · intro p p' r he
    have hu := take_ofFn_eq p p' r.val (fun i hi => he i hi)
    have h : TAgree tf stmtOf proofOf r.val (o p) (o p') :=
      tree_take_agree S Pv hF rnd ts A Q Pre tf stmtOf proofOf hcons hv (path p) (path p') r.val
        (by simp [path]) hu
    simpa only [hst] using (h.2 r le_rfl).1
  · intro p p' r he
    have hu := take_ofFn_eq p p' (r.val + 1) (fun i hi => he i (show i.val ≤ r.val by omega))
    have h : TAgree tf stmtOf proofOf (r.val + 1) (o p) (o p') :=
      tree_take_agree S Pv hF rnd ts A Q Pre tf stmtOf proofOf hcons hv (path p) (path p')
        (r.val + 1) (by simp [path]) hu
    simpa only [hst] using (h.2 r (by omega)).2 (by omega)
  · intro p p' r he hne
    let u := (path p).take r.val
    have hu : (path p').take r.val = u := (take_ofFn_eq p p' r.val (fun i hi => he i hi)).symm
    have hlen : u.length = r.val := by simp [u, path]
    obtain ⟨cc, g, hg, hf⟩ := NodeValid.sub F (lp).rounds (fun i z => z.idx i) (verRun S)
      u (m := 0) (by simpa using hv)
    simp only [Nat.zero_add, hlen] at hg
    obtain ⟨label, hl, hcompat⟩ := tree_child_labels S Pv hF rnd ts A Q Pre tf stmtOf proofOf
      hcons r (hb.2 r).1 (hb.2 r).2.2.2 hg
    have hval (w : (r : Fin μ) → Fin (ts.arity r)) (hw : (path w).take r.val = u) :
        tf.chal r (stmtOf (F c).out) (proofOf (o w)) = label (w r) := by
      rw [← hst w]
      have hsplit : path w = u ++ (w r : ℕ) :: (path w).drop (r.val + 1) := by
        rw [← hw, ← drop_ofFn_round (fun i => (w i : ℕ)) r]
        exact (List.take_append_drop _ _).symm
      change tf.chal r (stmtOf (f (path w)).out) (proofOf (f (path w)).out) = _
      rw [hsplit, hf]
      exact hl _ _
    rw [hval p rfl, hval p' hu]
    exact hcompat _ _ hne
  · let z (r : Fin μ) : Fin (ts.arity r) := ⟨0, (hb.2 r).1⟩
    refine ⟨z, ?_⟩
    have hz : path z = List.replicate μ 0 := List.ofFn_const μ 0
    change proofOf (f (path z)).out = proofOf (F c).out
    rw [hz, NodeValid.zeros F _ _ _ hv μ]

end Socket

end CredProofs.Model.Trees

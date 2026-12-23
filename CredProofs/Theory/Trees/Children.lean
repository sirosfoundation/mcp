import CredProofs.Theory.Trees.Path

/-! App. D.C. The challenge labelling each child of a valid node. App. D (recovery), annexes/recovery.tex. -/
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
/-- Each child has a challenge shared by its descendants. The labels of distinct children
are compatible, in either order. -/
theorem tree_child_labels (hcons : (lp).Consistent S) (r : Fin μ)
    (hk : 1 ≤ ts.arity r)
    (hsym : ∀ x y, (ts.round r).compat x y = (ts.round r).compat y x)
    {c : Fin (q + M) → Chal} {f : List ℕ → RunOut M q Out}
    (hv : NodeValid F (lp).rounds (fun i z => z.idx i) (verRun S)
      ((lp).rounds.drop r.val) c f) :
    ∃ label : Fin (ts.arity r) → Chal,
      (∀ a p, tf.chal r (stmtOf (f (a.val :: p)).out) (proofOf (f (a.val :: p)).out) = label a) ∧
      ∀ a b, a ≠ b → (ts.round r).compat (label a) (label b) = true := by
  let rd (u : Fin μ) : RoundData M Chal :=
    ⟨rnd u, ts.arity u - 1, (ts.arity u - 1) * (ts.round u).ell, (ts.round u).compat⟩
  have hr : (lp).rounds.drop r.val = rd r :: (lp).rounds.drop (r.val + 1) := by
    simpa only [rounds_tree] using drop_ofFn_round rd r
  rw [hr] at hv
  obtain ⟨j, hj, f0, sel, hg, hv0, hlen, hsel, hpw⟩ := hv
  let L := (c j, f0) :: sel
  change sel.length = ts.arity r - 1 at hlen
  have hL : L.length = ts.arity r := by simp only [L, List.length_cons]; omega
  have hi (a : Fin (ts.arity r)) : a.val < L.length := hL.symm ▸ a.isLt
  have hw (y : Chal × (List ℕ → RunOut M q Out)) (hy : y ∈ L) :
      ∃ cc : Fin (q + M) → Chal, cc j = y.1 ∧ (F cc).idx (rnd r) = some j ∧
        NodeValid F (lp).rounds (fun i z => z.idx i) (verRun S)
          ((lp).rounds.drop (r.val + 1)) cc y.2 := by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨c, rfl, hj, hv0⟩
    · obtain ⟨-, -, hidx, hvy⟩ := hsel y hy
      exact ⟨Function.update c j y.1, Function.update_self j _ _, hidx, hvy⟩
  have hchal (y : Chal × (List ℕ → RunOut M q Out)) (hy : y ∈ L) (p : List ℕ) :
      tf.chal r (stmtOf (y.2 p).out) (proofOf (y.2 p).out) = y.1 := by
    obtain ⟨cc, hval, hidx, hvy⟩ := hw y hy
    have ha := tree_rel S Pv hF rnd ts A Q Pre tf stmtOf proofOf hcons _ (r.val + 1)
      cc y.2 rfl hvy p
    obtain ⟨j', hj', -, hcr⟩ := leaf_round S rnd ts A Q Pre tf stmtOf proofOf hcons
      (NodeValid.leafOK F _ _ _ hvy) r
    obtain rfl : j' = j := Option.some.inj (hj'.symm.trans hidx)
    exact ((ha.2 r (by omega)).2 (by omega)).trans (hcr.trans hval)
  have hLpw : L.Pairwise (fun z y => (ts.round r).compat z.1 y.1 = true) :=
    List.pairwise_cons.mpr ⟨fun y hy => (hsel y hy).2.1, hpw⟩
  refine ⟨fun a => (L[a.val]'(hi a)).1, ?_, ?_⟩
  · intro a p
    rw [hg, graft_child (c j) f0 sel a.val (hi a)]
    exact hchal _ (List.getElem_mem (hi a)) p
  · intro a b hab
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hLpw _ _ (hi a) (hi b) hlt
    · rw [hsym]
      exact List.pairwise_iff_getElem.mp hLpw _ _ (hi b) (hi a) hgt

end Socket

end CredProofs.Model.Trees

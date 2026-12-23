import CredProofs.Theory.Trees.Wit

/-! App. D.C. Agreement of leaves with a common path prefix. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding

namespace Socket

open CredProofs.Model.Trees.Star

theorem TAgree.symm {Chal Out A Q : Type} {μ : ℕ} {Pre : Fin μ → Type}
    {tf : TreeFS μ A Q Chal Pre} {stmtOf : Out → A} {proofOf : Out → Q}
    {m : ℕ} {o o' : Out} (h : TAgree tf stmtOf proofOf m o o') :
    TAgree tf stmtOf proofOf m o' o :=
  ⟨h.1.symm, fun r hr => ⟨(h.2 r hr).1.symm, fun hlt => ((h.2 r hr).2 hlt).symm⟩⟩

theorem drop_ofFn_round {μ : ℕ} {β : Type} (g : Fin μ → β) (r : Fin μ) :
    (List.ofFn g).drop r.val = g r :: (List.ofFn g).drop (r.val + 1) := by
  have hr : r.val < (List.ofFn g).length := by simp
  rw [List.drop_eq_getElem_cons hr, List.getElem_ofFn]

theorem graft_child {α β : Type} (x : β) (f : List ℕ → α)
    (sel : List (β × (List ℕ → α))) (i : ℕ) (hi : i < ((x, f) :: sel).length) (p : List ℕ) :
    graft f sel (i :: p) = (((x, f) :: sel)[i]).2 p := by
  cases i with
  | zero => rfl
  | succ k =>
    have hk : k < sel.length := by simpa using hi
    simp [graft, List.getElem?_eq_getElem hk]

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal]
variable (S : StarSetting M Stmt Proof Commit H Chal Out) (Pv : OracleComp (ProverSpec H Chal) Out)
  {q : ℕ} {F : (Fin (q + M) → Chal) → RunOut M q Out}
  (hF : F ∈ support (fixedTape.eagerTable (posRun S Pv q))) {μ : ℕ}
  (rnd : Fin μ → Fin M) (ts : TreeSlot μ Chal) (A Q : Type) (Pre : Fin μ → Type)
  (tf : TreeFS μ A Q Chal Pre) (stmtOf : Out → A) (proofOf : Out → Q)
local notation "lp" => LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf

include hF in
/-- Removing the common prefix places both leaves below the same valid node. -/
theorem tree_common_prefix (hcons : (lp).Consistent S) {c : Fin (q + M) → Chal}
    {f : List ℕ → RunOut M q Out}
    (hv : NodeValid F (lp).rounds (fun i r => r.idx i) (verRun S) (lp).rounds c f)
    (u a b : List ℕ) :
    TAgree tf stmtOf proofOf u.length (f (u ++ a)).out (f (u ++ b)).out := by
  obtain ⟨c', g, hv', hg⟩ := NodeValid.sub F (lp).rounds (fun i r => r.idx i) (verRun S)
    u (m := 0) (by simpa using hv)
  simp only [Nat.zero_add] at hv'
  rw [hg a, hg b]
  have h := tree_rel S Pv hF rnd ts A Q Pre tf stmtOf proofOf hcons _ u.length c' g rfl hv'
  exact TAgree.trans tf stmtOf proofOf (h a) (h b).symm

include hF in
/-- Paths with the same first `m` indices agree through round `m`. -/
theorem tree_take_agree (hcons : (lp).Consistent S) {c : Fin (q + M) → Chal}
    {f : List ℕ → RunOut M q Out}
    (hv : NodeValid F (lp).rounds (fun i r => r.idx i) (verRun S) (lp).rounds c f)
    (a b : List ℕ) (m : ℕ) (hl : m ≤ a.length) (he : a.take m = b.take m) :
    TAgree tf stmtOf proofOf m (f a).out (f b).out := by
  have h := tree_common_prefix S Pv hF rnd ts A Q Pre tf stmtOf proofOf hcons hv
    (a.take m) (a.drop m) (b.drop m)
  rw [List.length_take, Nat.min_eq_left hl, List.take_append_drop, he, List.take_append_drop] at h
  exact h

end Socket

end CredProofs.Model.Trees

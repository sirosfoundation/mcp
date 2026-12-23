import CredProofs.Model.TreeRun

/-! §V and App. D.C. Linked, not stated in paper. See Evidence/Provenance.tsv. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees
open ENNReal
namespace Socket
open CredProofs.Model.Trees.Star

/-- App. D.C, Socket.PairSlot from the linked multi-round experiment. -/
structure PairSlot (Chal : Type) where
  compat : Chal → Chal → Bool
  ell : ℕ

/-- App. D.C, Socket.PairSlot.Bound from the linked multi-round experiment. -/
def PairSlot.Bound {Chal : Type} [Fintype Chal] (κ : PairSlot Chal) : Prop :=
  ∀ c : Chal, κ.compat c c = false ∧
    (Finset.univ.filter fun x => κ.compat c x = false).card ≤ κ.ell

/-- App. D.C, Socket.CompatPair from the linked multi-round experiment. -/
def CompatPair {Stmt Proof Commit Chal : Type} (fs : CompactFS Stmt Proof Commit Chal)
    (κ : PairSlot Chal) (s : Stmt) (π₁ π₂ : Proof) : Prop :=
  fs.TranscriptPair s π₁ π₂ ∧ κ.compat (fs.chal s π₁) (fs.chal s π₂) = true

/-- App. D.C, Socket.TreeFS from the linked multi-round experiment. -/
structure TreeFS (μ : ℕ) (Stmt Proof Chal : Type) (Pre : Fin μ → Type) where
  checks : Stmt → Proof → Bool
  pre : (r : Fin μ) → Stmt → Proof → Pre r
  chal : Fin μ → Stmt → Proof → Chal

/-- App. D.C, Socket.TreeFS.round from the linked multi-round experiment. -/
def TreeFS.round {μ : ℕ} {Stmt Proof Chal : Type} {Pre : Fin μ → Type}
    (tf : TreeFS μ Stmt Proof Chal Pre) (r : Fin μ) : CompactFS Stmt Proof (Pre r) Chal where
  checks := tf.checks
  firstMsg := tf.pre r
  chal := tf.chal r

/-- App. D.C, Socket.TreeSlot from the linked multi-round experiment. -/
structure TreeSlot (μ : ℕ) (Chal : Type) where
  arity : Fin μ → ℕ
  round : Fin μ → PairSlot Chal

/-- App. D.C, Socket.TranscriptTree from the linked multi-round experiment. -/
def TranscriptTree {μ : ℕ} {Stmt Proof Chal : Type} {Pre : Fin μ → Type}
    (tf : TreeFS μ Stmt Proof Chal Pre) (ts : TreeSlot μ Chal) (s : Stmt)
    (t : ((r : Fin μ) → Fin (ts.arity r)) → Proof) : Prop :=
  (∀ p, tf.checks s (t p) = true) ∧
  (∀ p p' (r : Fin μ), (∀ r' < r, p r' = p' r') → tf.pre r s (t p) = tf.pre r s (t p')) ∧
  (∀ p p' (r : Fin μ), (∀ r' ≤ r, p r' = p' r') → tf.chal r s (t p) = tf.chal r s (t p')) ∧
  (∀ p p' (r : Fin μ), (∀ r' < r, p r' = p' r') → p r ≠ p' r →
    (ts.round r).compat (tf.chal r s (t p)) (tf.chal r s (t p')) = true)

/-- App. D.C, Socket.treeKappa from the linked multi-round experiment. -/
noncomputable def treeKappa {μ : ℕ} {Chal : Type} (ts : TreeSlot μ Chal) (N : ℕ) : ℝ≥0∞ :=
  1 - ∏ r, (1 - ((ts.arity r - 1) * (ts.round r).ell : ℝ≥0∞) / N)
end Socket

open OracleComp OracleSpec ENNReal
namespace Socket
open CredProofs.Model.Trees.Star
variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- App. D.C, Socket.LayoutProof from the linked multi-round experiment. -/
inductive LayoutProof (M : ℕ) (Chal Out : Type) where
  | pair (i : Fin M) (κ : PairSlot Chal)
  | tree (μ : ℕ) (rnd : Fin μ → Fin M) (ts : TreeSlot μ Chal) (A Q : Type) (Pre : Fin μ → Type)
      (tf : TreeFS μ A Q Chal Pre) (stmtOf : Out → A) (proofOf : Out → Q)

/-- App. D.C, Socket.TreeLayout from the linked multi-round experiment. -/
structure TreeLayout (M : ℕ) (Chal Out : Type) (n : ℕ) where
  proof : Fin n → LayoutProof M Chal Out

/-- App. D.C, Socket.LayoutProof.kappa from the linked multi-round experiment. -/
noncomputable def LayoutProof.kappa {Chal Out : Type} (N : ℕ) : LayoutProof M Chal Out → ℝ≥0∞
  | .pair _ κ => (κ.ell : ℝ≥0∞) / N
  | .tree _ _ ts _ _ _ _ _ _ => treeKappa ts N

/-- App. D.C, Socket.LayoutProof.Wit from the linked multi-round experiment. -/
def LayoutProof.Wit {Chal Out : Type} (_S : StarSetting M Stmt Proof Commit H Chal Out) :
    LayoutProof M Chal Out → Type
  | .pair i _ => Proof i
  | .tree _ _ ts _ Q _ _ _ _ => ((r : Fin _) → Fin (ts.arity r)) → Q

/-- App. D.C, Socket.LayoutProof.Good from the linked multi-round experiment. -/
def LayoutProof.Good {Chal Out : Type} (S : StarSetting M Stmt Proof Commit H Chal Out)
    (o : Out) : (lp : LayoutProof M Chal Out) → lp.Wit S → Prop
  | .pair i κ, π₂ => CompatPair (S.fs i) κ (S.stmt i o) (S.proof i o) π₂
  | .tree _ _ ts _ _ _ tf stmtOf proofOf, t =>
      TranscriptTree tf ts (stmtOf o) t ∧ ∃ p, t p = proofOf o

/-- App. D.C, Socket.LayoutProof.Bounded from the linked multi-round experiment. -/
def LayoutProof.Bounded {Chal Out : Type} [Fintype Chal] (ℓ : ℕ) :
    LayoutProof M Chal Out → Prop
  | .pair _ κ => κ.Bound ∧ κ.ell ≤ ℓ
  | .tree μ _ ts _ _ _ _ _ _ => 1 ≤ μ ∧ ∀ r, 1 ≤ ts.arity r ∧ (ts.round r).Bound ∧
      (ts.round r).ell ≤ ℓ ∧ ∀ c c', (ts.round r).compat c c' = (ts.round r).compat c' c

/-- App. D.C, Socket.LayoutProof.Consistent from the linked multi-round experiment. -/
def LayoutProof.Consistent {Chal Out : Type} (S : StarSetting M Stmt Proof Commit H Chal Out) :
    LayoutProof M Chal Out → Prop
  | .pair _ _ => True
  | .tree _ rnd _ _ _ _ tf stmtOf proofOf => ∀ r o,
      (S.fs (rnd r)).checks (S.stmt (rnd r) o) (S.proof (rnd r) o) =
        tf.checks (stmtOf o) (proofOf o) ∧
      (S.fs (rnd r)).chal (S.stmt (rnd r) o) (S.proof (rnd r) o) =
        tf.chal r (stmtOf o) (proofOf o) ∧
      ∀ o', S.hashOf (rnd r) o = S.hashOf (rnd r) o' → stmtOf o = stmtOf o' ∧
        ∀ r' ≤ r, tf.pre r' (stmtOf o) (proofOf o) = tf.pre r' (stmtOf o') (proofOf o') ∧
          (r' < r → tf.chal r' (stmtOf o) (proofOf o) = tf.chal r' (stmtOf o') (proofOf o'))
end Socket

end CredProofs.Model.Trees

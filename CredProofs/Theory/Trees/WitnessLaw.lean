import CredProofs.Paper.Generic.Recovery

/-! App. D.C. Success of each supported return at the original statement. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec ENNReal

namespace Socket

open CredProofs.Model.Trees.Star
section xt

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
def TreeOutputsGood {n : ℕ} (S : StarSetting M Stmt Proof Commit H Chal Out)
    (Lay : TreeLayout M Chal Out n)
    (E : (q : ℕ) → OracleComp (unifSpec + Rewinding.rerunSpec (Fin (q + M) → Chal)
      (RunOut M q Out)) (Option (Out × ((t : Fin n) → (Lay.proof t).Wit S)))) : Prop :=
  ∀ (q : ℕ) (Pv : OracleComp (ProverSpec H Chal) Out) o ws (runs : ℕ),
    (some (o, ws), runs) ∈ support (Rewinding.fixedTape.attempt (posRun S Pv q) (E q)) →
      S.ok o = true ∧ ∀ t, (Lay.proof t).Good S o (ws t)
def treeExtractorSoundStatement {n : ℕ} (S : StarSetting M Stmt Proof Commit H Chal Out)
    (Lay : TreeLayout M Chal Out n) (ℓ : ℕ) : Prop :=
  (∀ t, (Lay.proof t).Consistent S) → (∀ t, (Lay.proof t).Bounded ℓ) →
  TreeOutputsGood S Lay (treeExtractor S Lay)

end xt
end Socket

end CredProofs.Model.Trees

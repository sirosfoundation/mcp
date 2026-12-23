import CredProofs.Theory.Trees.Prefix
import CredProofs.Theory.Trees.Averages

/-! App. D.C. Selected reruns agree on the statement and first message. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open CredProofs.Model.Trees.Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- The facts of a selected rerun at position `j` for entry `i`. -/
def SelOK (S : StarSetting M Stmt Proof Commit H Chal Out) {q : ℕ}
    (F : (Fin (q + M) → Chal) → RunOut M q Out) (c : Fin (q + M) → Chal) (i : Fin M)
    (j : Fin (q + M)) (y : Chal × RunOut M q Out) : Prop :=
  y.1 ≠ c j ∧ y.2 = F (Function.update c j y.1) ∧ y.2.idx i = some j ∧ verRun S i y.2 y.1 = true

variable (S : StarSetting M Stmt Proof Commit H Chal Out) (Pv : OracleComp (ProverSpec H Chal) Out)
  {q : ℕ} {F : (Fin (q + M) → Chal) → RunOut M q Out}
  (hF : F ∈ support (Rewinding.fixedTape.eagerTable (posRun S Pv q)))

omit [SampleableType Chal] in
include hF in
/-- A selected rerun shares the entry's hash input with the base. -/
theorem sel_hashOf {c : Fin (q + M) → Chal} {i : Fin M} {j : Fin (q + M)}
    (hj : (F c).idx i = some j) {y : Chal × RunOut M q Out} (hy : SelOK S F c i j y) :
    S.hashOf i y.2.out = S.hashOf i (F c).out := by
  obtain ⟨-, hy2, hidx, -⟩ := hy
  rw [hy2] at hidx ⊢
  exact (eagerTable_hashOf_eq S Pv q hF (fun k hk =>
    (Function.update_of_ne (ne_of_lt hk) _ _).symm) hj hidx).symm

omit [SampleableType Chal] in
include hF in
theorem sel_stmt_firstMsg {c : Fin (q + M) → Chal} {i : Fin M} {j : Fin (q + M)}
    (hj : (F c).idx i = some j) {y : Chal × RunOut M q Out} (hy : SelOK S F c i j y) :
    S.stmt i (F c).out = S.stmt i y.2.out ∧
      (S.fs i).firstMsg (S.stmt i (F c).out) (S.proof i (F c).out) =
        (S.fs i).firstMsg (S.stmt i y.2.out) (S.proof i y.2.out) := by
  obtain ⟨-, hy2, hidx, -⟩ := hy
  rw [hy2] at hidx ⊢
  exact eagerTable_stmt_firstMsg_eq S Pv q hF (fun k hk =>
    (Function.update_of_ne (ne_of_lt hk) _ _).symm) hj hidx
end Socket

end CredProofs.Model.Trees

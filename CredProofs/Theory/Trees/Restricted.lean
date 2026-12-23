import CredProofs.Paper.Generic.Recovery

/-! App. D.C. Restricting the success event to a chosen public output test. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open CredProofs.Model.Trees.Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

open Classical in
/-- `S` with acceptance restricted by `W`. -/
noncomputable def restrictS (S : StarSetting m Stmt Proof Commit H Chal Out) (W : Out → Prop) :
    StarSetting m Stmt Proof Commit H Chal Out :=
  { S with ok := fun o => S.ok o && decide (W o) }
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

omit [DecidableEq H] [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
open Classical in
theorem accRun_restrict (S : StarSetting m Stmt Proof Commit H Chal Out) (W : Out → Prop) {q : ℕ}
    (c : Fin (q + m) → Chal) (r : RunOut m q Out) :
    accRun (restrictS S W) c r = (accRun S c r && decide (W r.out)) := by
  change ((S.ok r.out && decide (W r.out)) && _) = ((S.ok r.out && _) && decide (W r.out))
  exact Bool.and_right_comm _ _ _

end Socket

end CredProofs.Model.Trees

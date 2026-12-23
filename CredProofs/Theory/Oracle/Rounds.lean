import CredProofs.Theory.Trees.Full

/-! §V.B and App. D. The linked multi-round proof uses the fixed tape and the product cost, including failed runs. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Theory.Oracle.Rounds
open OracleComp ENNReal Model Primitives

open Model.Trees.Star Model.Trees.Socket

theorem multiple_rounds : Paper.Lem.multiRound := by
  intro M n S P C H W O _ _ _ _ _ s l ℓ
  exact treeExtractionK' s l ℓ

end CredProofs.Theory.Oracle.Rounds

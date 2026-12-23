import CredProofs.Paper.Generic.Transfer
import CredProofs.Lemmas.Probability.OptionalProjection
import CredProofs.Theory.Composition.Reconstruction

/-! §VI.B. Apply reconstruction after bounding the two unfiltered retained laws. -/
namespace CredProofs.Theory.Reuse.Optional
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.OptionalProjection Lemmas.Probability.Distance

theorem optional_transfer_of_event_domination : Paper.Lem.optionalTransfer := by
  intro A B C x y cut p q x' y' k ε ζ α β old left right missing rebuild install
  have unfiltered := unmask cut x y p q ε ζ old left right missing
  refine ⟨unfiltered,?_⟩
  have recover := Composition.Reconstruction.distance_le_retained_add_reconstruction_errors
    p q x' y' k α β rebuild ((symmetry _ _).trans_le install)
  refine recover.trans ?_
  exact add_le_add (add_le_add unfiltered le_rfl) le_rfl

end CredProofs.Theory.Reuse.Optional

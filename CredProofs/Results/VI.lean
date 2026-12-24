import CredProofs.Results.IV
import CredProofs.Theory.Reuse.Matrix
import CredProofs.Theory.Reuse.Optional
import CredProofs.Theory.Reuse.Flag
import CredProofs.Theory.Reuse.Visible
import CredProofs.Theory.Reuse.Masked
import CredProofs.Theory.Reuse.Label
import CredProofs.Theory.Reuse.Separation

/-! Section VI and App. E. Read each reuse case with its original hypotheses. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Proved

theorem Cor.fail : Paper.Cor.fail :=
  Theory.Reuse.Failure.conditional_failure_of_covered_success

theorem «Prop».flag : Paper.«Prop».flag :=
  Theory.Reuse.Flag.separation

theorem Th.reuse : Paper.Th.reuse :=
  Theory.Reuse.Matrix.reuse

theorem «Prop».bit : Paper.«Prop».bit :=
  Theory.Reuse.Opening.separation

theorem Lem.optionalTransfer : Paper.Lem.optionalTransfer :=
  Theory.Reuse.Optional.optional_transfer_of_event_domination

theorem Cor.selected : Paper.Cor.selected :=
  Theory.Reuse.Selected.only_selected

theorem Lem.sandwich : Paper.Lem.sandwich :=
  Theory.Reuse.Transfer.projection_and_restoration

theorem cases (o : Paper.Reuse.Operation) (p : Paper.Reuse.Property) :
    Paper.Reuse.cell o p := Theory.Reuse.Matrix.reuse_case o p

end CredProofs.Proved

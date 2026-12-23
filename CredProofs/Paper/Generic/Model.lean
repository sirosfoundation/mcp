import CredProofs.Model.Admission
import CredProofs.Model.Early
import CredProofs.Model.Selection

/-! §§II–III. Reader-facing abbreviations share the actual underlying definitions. -/
namespace CredProofs.Paper.Def
open Model Primitives

/-- §III.A, eq:core. -/
abbrev core := @coreRelation

/-- §III.B, eq:predicate. -/
abbrev predicate := @Family.localRelation

/-- §III.C, eq:claim. -/
abbrev claim := @Installation.relation

/-- §III.C, eq:agreement. -/
abbrev agreement := @Installation.agreement

/-- §III.C, a single explaining row for the submitted packet. -/
abbrev explains := @Installation.explains

/-- §III.C, the independent-setup honest presentation. -/
abbrev presentation := @Installation.present

/-- §III.C, check the exact submitted components and context. -/
abbrev verification := @Installation.verify

/-- §IV.B, eq:project. -/
abbrev projections := @Installation.projects

/-- §IV.C, eq:issuance. -/
abbrev issuance := @Early.run

end CredProofs.Paper.Def

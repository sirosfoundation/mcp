import CredProofs.Security.Concrete.PublicSlots

/-! Public notice and table types for a single presentation. -/
namespace CredProofs.Security.Concrete.PublicServiceData
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model

open Concrete.PublicSlots
variable {Key Aux Out S T : Type}

abbrev Notice (K N D G B : Type) := Option (Packet K N D G B × Words) × Option Bool

abbrev Outcome (K N D G B F : Type) := Notice K N D G B × Cache K N D G F

end

end CredProofs.Security.Concrete.PublicServiceData

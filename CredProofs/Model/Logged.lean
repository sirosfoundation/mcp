import CredProofs.Model.Early

/-! §IV.C. The uniqueness condition concerns the complete authenticated vector
for each accepted setup and tape of one fixed wallet. -/
namespace CredProofs.LogReview
open Primitives Model Model.Installation

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} {s : Installation f a} (g : Early s)
  {T : Type} {cap : Nat} (w : g.Wallet T cap)

/-- §IV.C, The vector may be unique even if several credentials or opening tapes work. -/
def UniqueVector : Prop :=
  ∀ h t, g.accepted w h t →
    let z := g.writer w h t
    ∀ x y, opens (g.key t.1) h.1 z.1 z.2.1 x →
      opens (g.key t.1) h.1 z.1 z.2.1 y → x.1.messages = y.1.messages

end CredProofs.LogReview

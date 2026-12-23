import CredProofs.Model.Run

/-! §D.B–C. The direct comparison is conditional on the two
    programs agreeing away from prior contact. -/
namespace CredProofs.Schemes

/-- §D.B–C, share the same fresh draw, with arbitrary outputs on prior contact. -/
def contactOnly {T X : Type} (p : Law T) (hit : T → Prop) (x y : T → Law X) : Prop :=
  ∀ t, possible p t → ¬ hit t → sameLaw (x t) (y t)

end CredProofs.Schemes

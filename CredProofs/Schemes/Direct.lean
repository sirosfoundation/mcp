import CredProofs.Model.Run

/-! App. E.B–C. The direct comparison is conditional on the two
    programs agreeing away from prior contact. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Schemes

/-- App. E.B–C, share the same fresh draw, with arbitrary outputs on prior contact. -/
def contactOnly {T X : Type} (p : Law T) (hit : T → Prop) (x y : T → Law X) : Prop :=
  ∀ t, possible p t → ¬ hit t → sameLaw (x t) (y t)

end CredProofs.Schemes

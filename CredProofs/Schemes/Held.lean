import CredProofs.Model.History
import CredProofs.Schemes.Visible

/-! §VII.A, App. E. One issued and held credential. See Evidence/Provenance.tsv for the source and changes. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Schemes.Held
open CredProofs.Primitives
noncomputable section

/-- §VII.A, App. E, a prior address in scope belongs to the cover. -/
def cover {A W : Type} (t : Table A W) (relevant : A → Prop)
    (addresses : Finset A) : Prop :=
  ∀ a, (t a).isSome → relevant a → a ∈ addresses

open CredProofs.Model
variable {A W : Type} {o : Oracle A W}
variable (h : History o)

/-- §VII.A, App. E, pre-draw address cover across all eligible digests. -/
def covered {D : Type} (joint : Law (h.Public × h.Credential))
    (canAsk : h.Public → h.Request → D → A → Prop)
    (cover : h.Public → h.Request → Table A W → Finset A) : Prop :=
  ∀ g w, possible joint (g,w) → ∀ q t, h.reachable g w q t →
    Held.cover t (fun a => ∃ d, canAsk g q d a) (cover g q t)

/-- §VII.A, App. E, charge the relevant pre-draw count on the actual path. -/
def exposure (joint : Law (h.Public × h.Credential)) (r : Nat)
    (cover : h.Public → h.Request → Table A W → Finset A) :=
  h.charge (fun g q t => ((cover g q t).card : Cost) / r + ((2 : Cost)^250)⁻¹) joint

end
end CredProofs.Schemes.Held

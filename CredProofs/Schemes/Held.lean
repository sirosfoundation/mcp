import CredProofs.Model.History
import CredProofs.Schemes.Visible

/-! §VII.B, Appendix D. One issued and held credential. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.Held
open CredProofs.Primitives
noncomputable section

/-- §VII.B, Appendix D, a prior address in scope belongs to the cover. -/
def cover {A W : Type} (t : Table A W) (relevant : A → Prop)
    (addresses : Finset A) : Prop :=
  ∀ a, (t a).isSome → relevant a → a ∈ addresses

open CredProofs.Model
variable {A W : Type} {o : Oracle A W}
variable (h : History o)

/-- §VII.B, Appendix D, One issued and held credential · realDisplay. -/
def realDisplay (joint : Law (h.Public × h.Credential)) := h.real joint

/-- §VII.B, Appendix D, One issued and held credential · publicDisplay. -/
def publicDisplay (joint : Law (h.Public × h.Credential)) (sim : h.Simulator) :=
  h.simulated sim (Prod.fst <$> joint)

/-- §VII.B, Appendix D, one public program for all supported signing outcomes. -/
def publicStep [DecidableEq A] {G D R Digest : Type}
    (model : h.Public → h.Request → Law (Option (Visible.Atom G D R W)))
    (digest : h.Public → h.Request → (Fin 2 → G) → Digest)
    (extend : h.Public → h.Request → Digest → Visible.Atom G D R W →
      Law (h.Packet × List (A × W)))
    (verify : h.Public → h.Request → h.Packet → Table A W → Law (Bool × Table A W)) :
    h.Simulator := fun g q t => do
  let a ← model g q
  let y ← Visible.rebuild g q t digest extend a
  Visible.visible (verify g q) y

/-- §VII.B, Appendix D, pre-draw address cover across all eligible digests. -/
def covered {D : Type} (joint : Law (h.Public × h.Credential))
    (canAsk : h.Public → h.Request → D → A → Prop)
    (cover : h.Public → h.Request → Table A W → Finset A) : Prop :=
  ∀ g w, possible joint (g,w) → ∀ q t, h.reachable g w q t →
    Held.cover t (fun a => ∃ d, canAsk g q d a) (cover g q t)

/-- §VII.B, Appendix D, charge the relevant pre-draw count on the actual path. -/
def exposure (joint : Law (h.Public × h.Credential)) (r : Nat)
    (cover : h.Public → h.Request → Table A W → Finset A) :=
  h.charge (fun g q t => ((cover g q t).card : Cost) / r + ((2 : Cost)^250)⁻¹) joint

end
end CredProofs.Schemes.Held

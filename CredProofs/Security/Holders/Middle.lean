import CredProofs.Security.Holders.Funding

/-! §VII.C. Replace display alone. Signatures are drawn at enrollment and are still returned together on first release. -/
namespace CredProofs.Security.Holders.Middle
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster
open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool) (sim : s.Simulation)

open Batch

def hybrid : Access s := {live with display := fun q _ _ => sim.notice q}

theorem bundle (j : s.Journal) (xs : List (Item s)) :
    fill s (hybrid s live sim) j xs = fill s live j xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons y ys ih =>
    rcases y with ⟨i,q,a⟩
    simp only [fill,ih]
    rfl

theorem same (z : State s p) (u : Fin p.holders) :
    release s p (hybrid s live sim) b z u = release s p live b z u := by
  simp only [release,bundle]

end

end CredProofs.Security.Holders.Middle

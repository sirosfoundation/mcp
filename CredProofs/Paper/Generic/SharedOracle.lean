import CredProofs.Model.Ordered
import CredProofs.Model.History
import CredProofs.Model.Partners

/-! §V. Each experiment has its own observation and admissible information.
    Oracle entries are shared across steps, including those ending in refusal. -/
namespace CredProofs.Paper.Th
open Primitives Model

/-- §V.A, th:ordered, eq:ordered. Separate implications keep honest release
    independent of the optional privacy premise. -/
def ordered : Prop :=
  ∀ {A W : Type} {o : Oracle A W} (d : Ordered o),
    (∀ start loss, d.reliable start loss →
      probability d.real (fun x => x.verdict ≠ some true) ≤
        start + ∑ j ∈ Finset.range d.rounds, loss j) ∧
    (∀ b start loss, d.persistent b → d.localPrivacy b start loss →
      distance d.real (d.simulated b) ≤ start + ∑ j ∈ Finset.range d.rounds, loss j)

/-- §V.B, th:replay, eq:replay. State the original marginal, both failure
    events, actual residual probabilities and the complete execution bound. -/
def replay : Prop :=
  ∀ {A W : Type} {o : Oracle A W} (r : Replay A W o)
    [Fintype W] [Fintype r.Nonce] (b : Replay.Budget)
    (shuffle : W → Law (List W)) (e : r.Reader),
    r.layout b → r.faithful → Replay.randomOrder shuffle → r.resolves e shuffle →
    let trials := r.trials shuffle
    let tips := (b.multiplicity * (r.q + r.M) : Nat)
    let κ := (b.width : Cost) / Fintype.card W
    sameLaw (Prod.fst <$> trials) r.original ∧
    r.unsupported ≤ r.miss e shuffle ∧
    r.miss e shuffle ≤ ((b.Q * b.anticipated : Nat) : Cost) / Fintype.card r.Nonce +
      (tips : Cost) * κ + probability trials e.issuerEvent + probability trials e.localEvent ∧
    mean trials r.executions ≤ 1 + (tips : Cost)

end CredProofs.Paper.Th

namespace CredProofs.Paper.Lem
open Primitives Model

/-- §V.C, eq:history. Compare one fixed public configuration and one held
    credential before averaging. Charge only reached real requests. -/
def historyAt : Prop :=
  ∀ {A W : Type} {o : Oracle A W} (h : History o)
    (b : h.Simulator) (loss : h.Public → h.Request → Table A W → Cost)
    (g : h.Public) (w : h.Credential),
    (∀ q t, h.reachable g w q t →
      distance (h.showReal g w q t) (b g q t) ≤ loss g q t) →
    let real := h.prefixLaw (fun x => h.showReal x w) g (h.rounds g)
    distance real (h.prefixLaw b g (h.rounds g)) ≤
      mean real (fun t => (t.2.map fun r => loss g r.chosen.1 r.prior).sum)

end CredProofs.Paper.Lem

namespace CredProofs.Paper.Th
open Primitives Model

/-- §V.C, th:history, eq:history. Compare each fixed pair, then average over each
    admissible coupling of public information with a held credential. -/
def history : Prop :=
  Lem.historyAt ∧
  ∀ {A W : Type} {o : Oracle A W} (h : History o) (pub : Law h.Public)
    (b : h.Simulator) (loss : h.Public → h.Request → Table A W → Cost)
    (law : Law (h.Public × h.Credential)),
    sameLaw (Prod.fst <$> law) pub →
    (∀ g w, possible law (g,w) → ∀ q t, h.reachable g w q t →
      distance (h.showReal g w q t) (b g q t) ≤ loss g q t) →
    distance (h.real law) (h.simulated b pub) ≤ h.charge loss law

end CredProofs.Paper.Th

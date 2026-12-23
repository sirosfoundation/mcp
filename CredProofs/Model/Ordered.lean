import CredProofs.Model.Run
import CredProofs.Primitives.Oracle

/-! §V.A. The public state X contains the ordered presentation prefix.
    Private state is inaccessible to the simulator, release and verifier. -/
namespace CredProofs.Model
open Primitives
variable {A W : Type}

/-- §V.A, th:ordered, preparation and each step may write before stopping. -/
structure Ordered (o : Oracle A W) where
  Public : Type
  Secret : Type
  Packet : Type
  rounds : Nat
  initial : Table A W
  prepare : Table A W → Law (Option (Public × Secret) × Table A W)
  call : Nat → Public → Secret → Table A W → Law (Option (Public × Secret) × Table A W)
  release : Public → Law (Option Packet)
  verify : Packet → Table A W → Law (Bool × Table A W)
  good : Nat → Public → Table A W → Prop

namespace Ordered
variable {o : Oracle A W} (d : Ordered o)

/-- §V.A, actual live prefix or stop, with its current cache. -/
abbrev State := Option (d.Public × d.Secret) × Table A W

/-- §V.A, prefix and table after hiding all private inputs. -/
abbrev Visible := Option d.Public × Table A W

/-- §V.A, standalone public preparation and continuation. -/
structure Simulator where
  prepare : Table A W → Law d.Visible
  call : Nat → d.Public → Table A W → Law d.Visible

/-- §V.A, drop private prover state exactly once on a public observation. -/
def view (x : d.State) : d.Visible := (x.1.map Prod.fst,x.2)

/-- §V.A, no further calls after the first refusal. -/
def transition (i : Nat) (x : d.State) : Law d.State :=
  match x.1 with
  | none => pure x
  | some (p,h) => d.call i p h x.2

/-- §V.A, simulation receives only the public prefix and table. -/
def publicStep (b : d.Simulator) (i : Nat) (x : d.Visible) : Law d.Visible :=
  match x.1 with
  | none => pure x
  | some p => b.call i p x.2

/-- §V.A, the public release test is shared with the simulator. -/
def finish (x : d.Visible) : Law (Report d.Packet (Table A W)) := do
  let some p := x.1 | return refusal x.2
  let some packet ← d.release p | return refusal x.2
  let v ← d.verify packet x.2
  return ⟨some packet,x.2,some v.1,v.2⟩

/-- §V.A, reachable states after i actual calls or an earlier stop. -/
def path (i : Nat) := evolve (d.prepare d.initial) d.transition i

/-- §V.A, eq:ordered. Keep the final verifier read effects. -/
def real := d.path d.rounds >>= fun x => d.finish (d.view x)

/-- §V.A, eq:ordered. No retry or restart on failure. -/
def simulated (b : d.Simulator) :=
  evolve (b.prepare d.initial) (d.publicStep b) d.rounds >>= d.finish

/-- §V.A, a stopped prefix is never good. -/
def intact (i : Nat) (x : d.State) : Prop := succeeds (fun y => d.good i y.1 x.2) x.1

/-- §V.A, th:ordered. Test the invariant at every actual prefix, and require
    release and verification for every supported final choice. -/
def reliable (start : Cost) (loss : Nat → Cost) : Prop :=
  probability (d.path 0) (fun x => ¬ d.intact 0 x) ≤ start ∧
  (∀ i, i < d.rounds → ∀ x, possible (d.path i) x → d.intact i x →
    probability (d.transition i x) (fun y => ¬ d.intact (i+1) y) ≤ loss i) ∧
  ∀ x, possible (d.path d.rounds) x → d.intact d.rounds x →
    ∀ r, possible (d.finish (d.view x)) r → r.verdict = some true

/-- §V.A, eq:ordered. Every consistent private state is charged separately. -/
def localPrivacy (b : d.Simulator) (start : Cost) (loss : Nat → Cost) : Prop :=
  distance (d.view <$> d.path 0) (b.prepare d.initial) ≤ start ∧
  ∀ i, i < d.rounds → ∀ x, possible (d.path i) x →
    distance (d.view <$> d.transition i x) (d.publicStep b i (d.view x)) ≤ loss i

/-- §V.A, all calls preserve every prior answer, on refusal as well. -/
def persistent (b : d.Simulator) : Prop :=
  Oracle.consistent d.initial ∧
  (∀ x, possible (d.prepare d.initial) x → Oracle.extendsTable d.initial x.2) ∧
  (∀ x, possible (b.prepare d.initial) x → Oracle.extendsTable d.initial x.2) ∧
  (∀ i, i < d.rounds → ∀ (x : d.State) y, Oracle.consistent x.2 →
    possible (d.transition i x) y → Oracle.extendsTable x.2 y.2) ∧
  (∀ i, i < d.rounds → ∀ (x : d.Visible) y, Oracle.consistent x.2 →
    possible (d.publicStep b i x) y → Oracle.extendsTable x.2 y.2) ∧
  ∀ p t v, Oracle.consistent t → possible (d.verify p t) v → Oracle.extendsTable t v.2

end Ordered
end CredProofs.Model

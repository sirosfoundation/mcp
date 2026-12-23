import CredProofs.Model.Run
import CredProofs.Primitives.Oracle

/-! §V.C, th:history. Only the real world receives the credential.
    The observer sees the whole report and inherits the verifier table. -/
namespace CredProofs.Model
open Primitives
variable {A W : Type}

/-- §V.C, observer state, finite schedule, held credential and real display. -/
structure History (o : Oracle A W) where
  Public : Type
  Credential : Type
  Agent : Type
  Request : Type
  Packet : Type
  init : Public → Law (Agent × Table A W)
  rounds : Public → Nat
  budget : Public → Nat → Nat
  choose : (g : Public) → (j : Nat) → Agent → Table A W →
    Law (Client A W (Request × Agent) (budget g j))
  update : Public → Nat → Agent → Request → Report Packet (Table A W) → Law Agent
  showReal : Public → Credential → Request → Table A W → Law (Report Packet (Table A W))

namespace History
variable {o : Oracle A W} (h : History o)

/-- §V.C, the single public simulator used for each public configuration. -/
abbrev Simulator := h.Public → h.Request → Table A W → Law (Report h.Packet (Table A W))

/-- §V.C, the initial observer data and all subsequent public transitions. -/
structure Round where
  before : h.Agent × Table A W
  chosen : h.Request × h.Agent
  prior : Table A W
  report : Report h.Packet (Table A W)
  after : h.Agent

/-- §V.C, recorded prefixes include the starting state even at zero rounds. -/
abbrev Trace := (h.Agent × Table A W) × List h.Round

/-- §V.C, use the actual previous verifier table at the next observer call. -/
def current (t : h.Trace) : h.Agent × Table A W :=
  match t.2.getLast? with
  | none => t.1
  | some r => (r.after,r.report.verifier)

/-- §V.C, bounded observer reads occur before the fresh presentation draw. -/
def ask (g : h.Public) (j : Nat) (t : h.Trace) :=
  o.run (h.current t).2 (h.choose g j (h.current t).1 (h.current t).2)

/-- §V.C, the same observer continuation follows both display algorithms. -/
def round (b : h.Simulator) (g : h.Public) (j : Nat) (t : h.Trace) : Law h.Trace := do
  let (q,u) ← h.ask g j t
  let r ← b g q.1 u
  let y ← h.update g j q.2 q.1 r
  return (t.1,t.2 ++ [⟨h.current t,q,u,r,y⟩])

/-- §V.C, held input and fresh preparation coins at each step. -/
def prefixLaw (b : h.Simulator) (g : h.Public) (j : Nat) : Law h.Trace :=
  evolve ((fun z => (z,[])) <$> h.init g) (h.round b g) j

/-- §V.C, actual path up to a public request and prior table. -/
def reachable (g : h.Public) (w : h.Credential) (q : h.Request) (u : Table A W) : Prop :=
  ∃ j, j < h.rounds g ∧ ∃ t,
    possible (h.prefixLaw (fun x => h.showReal x w) g j) t ∧
    ∃ a, possible (h.ask g j t) ((q,a),u)

/-- §V.C, eq:history. Draw a public configuration and credential once. -/
def real (law : Law (h.Public × h.Credential)) : Law (h.Public × h.Trace) := do
  let (g,w) ← law
  return (g, ← h.prefixLaw (fun x => h.showReal x w) g (h.rounds g))

/-- §V.C, eq:history. The simulator receives only the public marginal. -/
def simulated (b : h.Simulator) (marginal : Law h.Public) : Law (h.Public × h.Trace) := do
  let g ← marginal
  return (g, ← h.prefixLaw b g (h.rounds g))

/-- §V.C, charge each request and its pre-draw table along the real path. -/
noncomputable def charge (loss : h.Public → h.Request → Table A W → Cost)
    (law : Law (h.Public × h.Credential)) : Cost :=
  mean (h.real law) fun z => (z.2.2.map fun r => loss z.1 r.chosen.1 r.prior).sum

end History
end CredProofs.Model

import CredProofs.Model.Service

/-! §V.D, interleaved comparison on the original pre-challenge state.
    Only the external strategy state, table and entitlement log are compared. -/
namespace CredProofs.Model.Service
open Primitives
variable {A W X : Type} {o : Oracle A W}
    (s : Service o) (b : Limits) (mode : Option s.Simulation)

/-- §V.D, early termination does not run any subsequent strategy node. -/
def execute : (n : Nat) → s.Journal → s.Strategy X n → Law (Option X × s.Journal)
  | 0,j,p => (fun x => (some x,j)) <$> p
  | n+1,j,p => do
    match ← p with
    | .inl x => return (some x,j)
    | .inr (a,k) =>
      let (reply,y) ← s.step b mode j a
      if y.stopped then return (none,y)
      else execute n y (k reply)

/-- §V.D, compare the entitled journal, including order and duplicates.
    The nonce trail is retained in state for subsequent freshness scoring. -/
def observe (x : Option X × s.Journal) :=
  (x.1,x.2.table,x.2.entitled)

/-- §V.D, eq:multiuser. Public client and real service use the same strategy. -/
def phase {n : Nat} (p : s.Strategy X n) :=
  s.observe <$> s.execute b mode n s.start p

/-- §V.D, public refusal splitting and ordinary signing on first release. -/
def splitting (sim : s.Simulation) (δ : Cost) : Prop :=
  ∀ q, s.admitted q = true → ∃ d : Law s.Credential,
    sameLaw (s.issue q) (do
      if ← sim.ready q then return some (← d)
      else return none) ∧ distance (some <$> d) (s.issue q) ≤ δ

/-- §V.D, a live display reached on an actual eager history. -/
def liveAt {n : Nat} (p : s.Strategy X n) (q : s.Request) (nonce : s.Nonce)
    (t : Table A W) : Prop :=
  ∃ x, possible (s.execute b none n s.start p) x ∧ (q,nonce,t) ∈ x.2.visits

/-- §V.D, th:multiuser, uniform joint simulation for a fixed supported credential. -/
def displayBound {n : Nat} (p : s.Strategy X n) (sim : s.Simulation)
    (ε : s.Request → s.Nonce → Table A W → Cost) : Prop :=
  ∀ m q h, possible (s.enroll m) (q,h) → s.admitted q = true →
    ∀ a, possible (s.issue q) (some a) →
    ∀ nonce t, s.liveAt b p q nonce t →
    distance (s.display q h a nonce t) (sim.notice q nonce t) ≤ ε q nonce t

/-- §V.D, eq:multiuser. Failed and over-budget reservations do not create visits. -/
noncomputable def charge {n : Nat} (p : s.Strategy X n)
    (ε : s.Request → s.Nonce → Table A W → Cost) : Cost :=
  mean (s.execute b none n s.start p) fun z =>
    (z.2.visits.map fun v => ε v.1 v.2.1 v.2.2).sum

/-- §V.D, every reached display including refusal respects the table allowance. -/
def growth {n : Nat} (p : s.Strategy X n) : Prop :=
  ∀ m q h, possible (s.enroll m) (q,h) → s.admitted q = true →
    ∀ a, possible (s.issue q) (some a) →
    ∀ nonce t, s.liveAt b p q nonce t → ∀ r, possible (s.display q h a nonce t) r →
      Oracle.extendsTable t r.2 ∧
      ∃ addresses : List A, addresses.length ≤ b.growth ∧
        ∀ x, t x = none → (r.2 x).isSome → x ∈ addresses

/-- §V.D, a policy-admitted supplementary call is made first. Its response
    parameterizes the public simulator. Refusal prevents all service steps.
    The client counter and successful records include the initial query. -/
def supplementRun (draw : Law s.Request)
    (make : s.Request → s.Credential → s.Simulation)
    {n : Nat} (p : s.Strategy X n) :
    Law (Nat × List s.Request × Option (Option X × s.Journal)) := do
  let m ← draw
  let some a ← s.issue m | return (1,[],none)
  let z ← s.execute b (some (make m a)) n s.start p
  return (z.2.calls + 1,m :: z.2.successes,some z)

end CredProofs.Model.Service

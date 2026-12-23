import CredProofs.Model.Early
import CredProofs.Model.Change
import CredProofs.Model.Contracts

/-! §IV. Each definition is a statement for independent review before proof.
    No verifier security conclusion is an input to a different property. -/
namespace CredProofs.Paper
open Model Primitives
namespace Th

/-- §IV.A, th:complete, eq:completeness. Fix one honest experiment at an
    eligible input before the setup. Charge only the first failed stage. -/
def complete : Prop :=
  ∀ (h : Honest) (prep head rest : Cost), h.requirements prep head rest →
    h.failure ≤ prep + head + rest

/-- §IV.B, th:knowledge, eq:knowledge. For each admitted writer choose one
    reader before the setup and tape. The budget selects the local and joint
    classes before quantifying over writers. The binding term occurs once. -/
def knowledge : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) (key : I → a.Key)
    (budget : Nat) (clients : Nat → s.Classes key) (program : Nat → (s.trial key).Rules) (head rest bind : Cost),
    s.qualified key (clients budget) head rest bind →
    (∀ (T : Type) (t : Law T) (p : s.Writer T), (program budget).writer T t p →
      s.closes key (clients budget) t p (fun e => (program budget).reader T t p (s.ordinary key e))) →
    (s.trial key).Knowledge (program budget) (head + rest + bind)

/-- §IV.B, eq:knowledge, opening-preserving version for an eligible class. -/
def openings : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) (key : I → a.Key)
    (budget : Nat) (clients : Nat → s.Classes key) (program : Nat → (s.openedTrial key).Rules) (head rest bind : Cost),
    s.qualified key (clients budget) head rest bind →
    (∀ (T : Type) (t : Law T) (p : s.Writer T), (program budget).writer T t p →
      s.closes key (clients budget) t p (fun e => (program budget).reader T t p (s.joint key e))) →
    (s.openedTrial key).Knowledge (program budget) (head + rest + bind)

/-- §IV.C, th:issue, eq:issuance. The bound uses the actual forwarding client.
    Its query cap is the same index as the wallet's cap. The resource budget for
    local clients also includes the signing phase in the binding experiment. -/
def issue : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (g : Early s)
    (T : Type) (cap : Nat) (w : g.Wallet T cap) (budget : Nat)
    (clients : Nat → s.Classes g.key)
    (reader : g.Extract T → Prop)
    (client : Early.Forger (c := c) (a := a) T cap → Prop) (head rest bind : Cost),
    g.publicVectors →
    s.qualified g.key (clients budget) head rest bind →
    s.closes g.key (clients budget) (g.marginal w) (g.writer w) (fun e =>
      reader (s.joint g.key e) ∧ client (g.forward w (s.joint g.key e))) →
    ∃ e : g.Extract T, reader e ∧ client (g.forward w e) ∧
      g.unsupported w ≤ g.miss w e ∧
      g.miss w e ≤ head + rest + bind + g.forge (g.forward w e)

/-- §IV.D, th:direct-privacy, eq:privacy. One admissible simulator for every
    fixed valid input. The public dummy is chosen before the input. -/
def directPrivacy : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a)
    (d : c.Message) (head : s.core.Simulator) (rest : f.Simulator s.members)
    (admissible : s.Simulator → Prop) (δ ε : Cost),
    s.independentVisible → c.PublicHiding → s.corePrivate head δ → s.familyPrivate rest ε →
    admissible (s.dummy d head rest) →
    ∃ b, admissible b ∧ s.Accurate b (δ + ε)

end Th
namespace Lem

/-- §IV.E, lem:rebuild. The same randomized function acts on both retained laws. -/
def rebuild : Prop :=
  ∀ {X Y : Type} (x y : Law X) (x' y' : Law Y) (k : X → Law Y) (α β : Cost),
    distance x' (x >>= k) ≤ α → distance y' (y >>= k) ≤ β →
    distance x' y' ≤ distance x y + α + β

end Lem
end CredProofs.Paper

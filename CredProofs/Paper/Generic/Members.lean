import CredProofs.Model.Members
import CredProofs.Model.Stages
import CredProofs.Model.Contracts
import CredProofs.Paper.Generic.Model
import CredProofs.Model.Retained

/-! §IV and App. B.B. Canonical specialization of the block argument.
    A member receives the common parameter from the challenger and sees
    the other member coordinates on the projected prover tape. No old suite or issuer theorem is assumed. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Paper.Lem
open Model Model.Installation Primitives

/-- §IV.A, eq:completeness. The staged experiment scores the actual
    independent program, with all component results still present. -/
def stages : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) k x w,
    s.eligible k x w →
    (s.stages k x w).failure = s.failure k x w ∧
    ∀ C F, (s.stages k x w).requirements 0 C F → s.failure k x w ≤ C + F

/-- §IV.C, a public vector log explains this original submission exactly
    when one opening-preserving witness has its whole vector in that log. -/
def vectorExplains : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (g : Early s)
    (T : Type) (cap : Nat) (w : g.Wallet T cap) (h : s.Parameters)
    (t : g.Tape T) (log : List (Early.Vector c L)), g.publicVectors →
    let z := g.writer w h t
    (∃ row ∈ log.map g.encode, Def.explains (a := a) (f := f) (g.key t.1) h.1 row z.1 z.2.1) ↔
      ∃ r, g.recovered w h t log r

/-- §IV.A, the failure of the independent suite is at most the sum
    of failure bounds for its individual selected occurrences. -/
def memberComplete : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) (δ : Fin f.count → Cost),
    (∀ i u x w, possible c.setup u → f.localRelation u i x w →
      (s.members i).failure () u x w ≤ δ i) →
    s.familyComplete (∑ i, δ i)

/-- App. B.B, eq:project. The canonical occurrence projections themselves
    must satisfy both split/merge laws and acceptance and witness transport. -/
def wiring : Prop :=
  ∀ {c : Commitment} {L N : Nat} (f : Family c L N) (ms : f.Members),
    (f.blocks ms).wired

/-- App. B.B, projection onto individual members only needs class closure
    and the individual projected knowledge bounds. -/
def members : Prop :=
  ∀ {c : Commitment} {L N : Nat} (f : Family c L N) (ms : f.Members)
    (q : (f.game ms).Rules) (rules : (i : Fin f.count) → (f.memberGame ms i).Rules)
    (δ : Fin f.count → Cost), (f.blocks ms).closes q rules →
    (∀ i, (f.memberGame ms i).Knowledge (rules i) (δ i)) →
    (f.game ms).Knowledge q (∑ i, δ i)

/-- App. B.B, eq:knowledge. Pay each selected member once and binding once. -/
def memberKnowledge : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) (key : I → a.Key)
    (b : s.Classes key) (rules : (s.trial key).Rules)
    (qs : (i : Fin f.count) → (f.memberGame s.members i).Rules)
    (C B : Cost) (δ : Fin f.count → Cost),
    (s.coreTrial key).Knowledge b.core C → c.Binding b.binding B →
    (f.blocks s.members).closes b.family qs →
    (∀ i, (f.memberGame s.members i).Knowledge (qs i) (δ i)) →
    (∀ (T : Type) (t : Law T) (p : s.Writer T), rules.writer T t p →
      s.closes key b t p (fun e => rules.reader T t p (s.ordinary key e))) →
    (s.trial key).Knowledge rules (C + (∑ i, δ i) + B)

/-- App. B.B, eq:issuance. The member classes must cover the actual issuance
    projections, independently of any admission for presentation alone. -/
def memberIssue : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (g : Early s)
    (T : Type) (cap : Nat) (w : g.Wallet T cap) (b : s.Classes g.key)
    (reader : g.Extract T → Prop)
    (client : Early.Forger (c := c) (a := a) T cap → Prop)
    (qs : (i : Fin f.count) → (f.memberGame s.members i).Rules)
    (C B : Cost) (δ : Fin f.count → Cost),
    g.publicVectors → (s.coreTrial g.key).Knowledge b.core C → c.Binding b.binding B →
    (f.blocks s.members).closes b.family qs →
    (∀ i, (f.memberGame s.members i).Knowledge (qs i) (δ i)) →
    s.closes g.key b (g.marginal w) (g.writer w) (fun e =>
      reader (s.joint g.key e) ∧ client (g.forward w (s.joint g.key e))) →
    ∃ e : g.Extract T, reader e ∧ client (g.forward w e) ∧
      g.unsupported w ≤ g.miss w e ∧
      g.miss w e ≤ C + (∑ i, δ i) + B + g.forge (g.forward w e)

/-- App. B.B, eq:privacy. Independent member simulations at the same actual
    inputs and fresh slot coins, with one public dummy for the joint view. -/
def memberDirect : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) (d : c.Message)
    (head : s.core.Simulator) (sim : (i : Fin f.count) → (s.members i).Simulator)
    (eligible : s.Simulator → Prop) (C : Cost) (δ : Fin f.count → Cost),
    c.PublicHiding → s.corePrivate head C →
    (∀ i u x w, possible c.setup u → f.localRelation u i x w →
      distance ((s.members i).real u x w) ((s.members i).simulated (sim i) u x) ≤ δ i) →
    eligible (s.dummy d head (f.byMember s.members sim)) →
    ∃ b, eligible b ∧ s.honestSetup b ∧ s.Accurate b (C + ∑ i, δ i)


/-- App. B.B, component bounds together. Independent setup and presentation
    draws at fixed openings are built into Family.view and Family.byMember.
    The privacy implication without perfect completeness is memberDirect. -/
def memberPerfect : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) (d : c.Message)
    (head : s.core.Simulator) (sim : (i : Fin f.count) → (s.members i).Simulator)
    (eligible : s.Simulator → Prop) (C : Cost) (δ : Fin f.count → Cost),
    s.coreComplete 0 →
    (∀ i u x w, possible c.setup u → f.localRelation u i x w →
      (s.members i).failure () u x w ≤ 0) →
    c.PublicHiding → s.corePrivate head C →
    (∀ i u x w, possible c.setup u → f.localRelation u i x w →
      distance ((s.members i).real u x w) ((s.members i).simulated (sim i) u x) ≤ δ i) →
    eligible (s.dummy d head (f.byMember s.members sim)) →
    s.Reliable 0 ∧ ∃ b, eligible b ∧ s.honestSetup b ∧ s.Accurate b (C + ∑ i, δ i)

end CredProofs.Paper.Lem

import CredProofs.Model.Bridge
import CredProofs.Model.Selection
import CredProofs.Model.Extensions
import CredProofs.Model.Early
import CredProofs.Model.Retained

/-! App. B. These obligations connect projected games to their original
    public parameters, submitted values and tape. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Paper.Lem
open Model Model.Installation Primitives

/-- §III.C, eq:core and eq:predicate. Conversion uses exactly one blinding
    per committed coordinate, including on an overlapping layout. -/
def conversion : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) k x w,
    s.eligible k x w → ∀ u ρ,
    let C := commitments u x.2 w.messages ρ
    coreRelation a k u (coreInput x C) (coreWitness w ρ) ∧
    f.relation u (x.2,C) (familyWitness x.2 w ρ)

/-- §III.C, eq:claim. Local readers must authenticate and open the same
    commitments. Either deliver the entire witness or exhibit a binding event. -/
def assembly : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} k u (x : Statement f I) C
    (v : CoreWitness c a N) (ws : f.Witness),
    coreRelation a k u (coreInput x C) v → f.relation u (x.2,C) ws →
    Installation.agreement u x.2 C v ws ∧
    (succeeds (opens k u x C) (combine (some v,some ws)) ∨
      succeeds (c.conflict u) (firstConflict x.2 (some v,some ws)))

/-- App. B.A, eq:agreement. Shared values suffice. Identical coins require the
    separate local injectivity property. -/
def agreement : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (u : c.Parameter) (q : f.Request)
    (C : Fin N → c.Word) (v : CoreWitness c a N) (ws : f.Witness),
    Installation.agreement u q C v ws →
    ((sameValues q v ws ∧
      (c.BlinderInjective u → ∀ i j, (ws i).coins j = v.coins (q.slots i j))) ∨
      succeeds (c.conflict u) (firstConflict q (some v,some ws))) ∧
    (comparisons q v ws).length = ∑ i, (f.member i).arity

/-- App. B.A, adding one member preserves the same successful row given actual
    predicate evidence, or yields a conflicting opening on one of its slots. -/
def extendRecord : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (p : Extra c f.Context L N)
    k u (row : a.Record) (x : Statement f I) C (e : Evidence f a) (r : p.Returned),
    opens k u x C e → a.matchRecord x.1 row e.1.messages e.1.credential →
    p.valid u x.2 C r →
    (opens k u x C e ∧ a.matchRecord x.1 row e.1.messages e.1.credential ∧
      p.predicate.holds (x.2.positions ∘ p.slots) p.input
        (e.1.messages ∘ x.2.positions ∘ p.slots) r.auxiliary) ∨
    p.conflict u x.2 e r

/-- §IV.B and App. B.B, eq:project. Include the projected writer's actual output
    and same local reader, not just the public setup. -/
def project : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) (key : I → a.Key)
    {T : Type} (t : Law T) (p : s.Writer T) (e : s.Readers T),
    sameLaw ((s.coreTrial key).run (s.coreTape t) (s.submitCore key p) e.core) (do
      let h ← s.setup
      let v ← t
      let z := p h v
      let l ← s.readBoth e h v
      return (h.2.1,(h.1,coreInput z.1 z.2.1,z.2.2.1),l.1)) ∧
    sameLaw ((f.game s.members).run (s.familyTape t) (s.projectFamily p) e.family) (do
      let h ← s.setup
      let v ← t
      let z := p h v
      let l ← s.readBoth e h v
      return ((h.1,h.2.2),(h.1,(z.1.2,z.2.1),z.2.2.2),l.2))

/-- App. B.B, qualification of an ordered suite from independent occurrences,
    including an empty suite or repeated rule with separate parameters. -/
def selection : Prop :=
  ∀ (g : Challenge) {n : Nat} (b : Selection.Blocks g n) (q : g.Rules)
    (δ : Fin n → Cost), b.qualifies q δ → g.Knowledge q (∑ i, δ i)

/-- App. B.B, member-wise bounds use the local statement and opening fixed
    before each independent parameter draw. -/
def memberPrivacy : Prop :=
  ∀ {c : Commitment} {L N : Nat} (f : Family c L N) (ms : f.Members)
    (sim : (i : Fin f.count) → (ms i).Simulator) (δ : Fin f.count → Cost),
    (∀ i u x w, possible c.setup u → f.localRelation u i x w →
      distance ((ms i).real u x w) ((ms i).simulated (sim i) u x) ≤ δ i) →
    ∀ u (x : f.Input) v, possible c.setup u → f.WellFormed x.1 → f.relation u x v →
      distance (f.view ms u x v) (f.simulation ms (f.byMember ms sim) u x) ≤ ∑ i, δ i

/-- App. B.B, total preparation and successful local execution at every supported input. -/
def perfect : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a),
    (∀ k u x w, possible c.setup u → a.registered x.issuer k →
      coreRelation a k u x w → s.core.failure k u x w = 0) →
    (∀ i u x w, possible c.setup u → f.localRelation u i x w →
      (s.members i).failure () u x w = 0) →
    s.Reliable 0

/-- App. B.B, actual successful log retained on the same origin when forwarding. -/
def forwardLaw : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (g : Early s)
    (T : Type) (cap : Nat) (w : g.Wallet T cap) (e : g.Extract T),
    let b := g.forward w e
    sameLaw ((fun z => (z.2.1.1,z.2.2.1,
      z.2.2.2.map fun y => (y.1.messages,y.1.credential))) <$> g.run w e)
      (do
        let (i,st) ← a.generate
        let (t,d) ← interact (g.step i) cap (st,[]) (b.start i)
        return (i,d.2,← b.finish i t))

end CredProofs.Paper.Lem

namespace CredProofs.Paper.Lem
open Model Model.Converter Primitives

/-- App. B.C, app:bridge. This optional comparison uses an actual earlier
    opening reader, independently of the direct suite route. -/
def bridgeKnowledge : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}
    (old new : Side f ms) (d : Converter old new) ko kn
    (a : (new.installation.coreTrial kn).Rules)
    (b : (old.installation.openedTrial ko).Rules)
    (q : (new.installation.openedTrial kn).Rules)
    (binding : c.Client → Prop) (C E B : Cost),
    preserves old new d ko kn →
    (new.installation.coreTrial kn).Knowledge a C →
    (old.installation.openedTrial ko).Knowledge b E → c.Binding binding B →
    (∀ T t p, q.writer T t p →
      closed old new d ko kn t p a b binding (q.reader T t p)) →
    (new.installation.openedTrial kn).Knowledge q (C + E + B)

/-- App. B.C, app:bridge, pay for the actual new issuer client at the wallet cap. -/
def bridgeIssue : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}
    (old new : Side f ms) (d : Converter old new) ko (g : Early new.installation)
    (T : Type) (cap : Nat) (w : g.Wallet T cap)
    (a : (new.installation.coreTrial g.key).Rules)
    (b : (old.installation.openedTrial ko).Rules) (binding : c.Client → Prop)
    (reader : g.Extract T → Prop)
    (client : Early.Forger (c := c) (a := new.auth) T cap → Prop) (C E B : Cost),
    g.publicVectors → preserves old new d ko g.key →
    (new.installation.coreTrial g.key).Knowledge a C →
    (old.installation.openedTrial ko).Knowledge b E → c.Binding binding B →
    closed old new d ko g.key (g.marginal w) (g.writer w) a b binding
      (fun r => reader r ∧ client (g.forward w r)) →
    ∃ r : g.Extract T, reader r ∧ client (g.forward w r) ∧
      g.unsupported w ≤ g.miss w r ∧ g.miss w r ≤ C + E + B + g.forge (g.forward w r)

end CredProofs.Paper.Lem

import CredProofs.Paper.Generic.Composition
import CredProofs.Model.Selection
import CredProofs.Model.Attachment

/-! §IV.E and §VI.A. The honest rules apply at one fixed eligible input with
    a covered old counterpart. A security rule about *adversarial* submissions
    instead quantifies over the allowed writers for the final family. -/
namespace CredProofs.Paper.EditRule
open Model Primitives

/-- §VI.A, tab:changes, projection of an eligible old real execution
    at the extending input. Retained success follows old success. -/
def removeFailure : Prop :=
  ∀ {A B : Type} (old : Law A) (new : Law B) (drop : A → B)
    (passes : A → Prop) (kept : B → Prop) (F : Cost),
    sameLaw (drop <$> old) new → (∀ x, possible old x → passes x → kept (drop x)) →
    probability old (fun x => ¬ passes x) ≤ F →
    probability new (fun y => ¬ kept y) ≤ F

/-- §VI.A, tab:changes. Fix one smaller public simulator across all valid
    witnesses before choosing an eligible extension for each of them.
    Both projections use exactly the same deletion map on that extension. -/
def removePrivacy : Prop :=
  ∀ {A B Q W : Type} (valid : Q → W → Prop)
    (real : Q → W → Law B) (sim : Q → Law B) (ε : Cost),
    (∀ q w, valid q w → ∃ (x y : Law A) (drop : A → B),
      sameLaw (drop <$> x) (real q w) ∧ sameLaw (drop <$> y) (sim q) ∧
      distance x y ≤ ε) →
    ∀ q w, valid q w → distance (real q w) (sim q) ≤ ε

/-- §IV.E, tab:changes. Identity retention for addition, actual deletion for
    replacement. The bound counts added failure on retained successes only. -/
def attachFailure : Prop :=
  ∀ (d : Edit) (z : Added d) (F δ : Cost), F ≤ 1 → δ ≤ 1 → d.restriction →
    probability d.real (fun x => ¬ d.oldAccept x) ≤ F → z.wired → z.complete δ →
    d.failure ≤ probability d.real (fun x => ¬ d.oldAccept x) +
      (1 - probability d.real (fun x => ¬ d.oldAccept x)) * δ ∧
    d.failure ≤ F + (1-F) * δ

/-- §IV.E, tab:changes. The public randomized map appends the simulated pair
    on the whole simulated support, even when a retained component refused. -/
def attachPrivacy : Prop :=
  ∀ (d : Edit) (z : Added d) (target : Law (d.Kept × d.Extra))
    (admitSim : (d.Source → Law (d.Kept × d.Extra)) → Prop) (ε δ : Cost), d.covered →
    distance d.real d.simulated ≤ ε → z.wired → z.accurate δ →
    sameLaw target ((d.drop <$> d.simulated) >>= d.rebuild) →
    admitSim (fun x => d.rebuild (d.drop x)) →
    ∃ k, admitSim k ∧ sameLaw target (d.simulated >>= k) ∧ distance d.extended target ≤ ε + δ

/-- §IV.E, a new local system over the same slots at a fixed valid input.
    The verifier, on all retained outcomes, uses actual public data. -/
def instantiate : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) k x w
    (b : s.Simulator) (p : Attachment f) (v : p.predicate.Auxiliary)
    (h : p.system.Simulator), s.eligible k x w → p.valid x.2 w.messages v →
    let d := p.edit s k x w b v h
    let z := p.added s k x w b v h
    d.restriction ∧ z.wired ∧ sameLaw d.extended (p.display s x w v) ∧
      sameLaw (p.simulate s x b h) (d.simulated >>= d.rebuild)

/-- §VI.A, eq:project. The family challenge is independent of authentication.
    Its admissibility class stays fixed in both installations. -/
def sameFamily : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}
    (old new : Side f ms), f.game old.installation.members = f.game new.installation.members

/-- §VI.A, tab:changes. One family assessment can precede the choice of a
    credential implementation, whose actual projection must be admissible. -/
def changeKnowledge : Prop :=
  ∀ {c : Commitment} {L N : Nat} (f : Family c L N) (ms : f.Members)
    (q : (f.game ms).Rules) (F : Cost), (f.game ms).Knowledge q F →
    ∀ (new : Side f ms) (key : new.Issuer → new.auth.Key)
      (b : new.installation.Classes key) (rules : (new.installation.trial key).Rules)
      (C B : Cost),
    b.family = q → (new.installation.coreTrial key).Knowledge b.core C →
    c.Binding b.binding B →
    (∀ (T : Type) (t : Law T) (p : new.installation.Writer T), rules.writer T t p →
      new.installation.closes key b t p
        (fun e => rules.reader T t p (new.installation.ordinary key e))) →
    (new.installation.trial key).Knowledge rules (C + F + B)

/-- §VI.A, tab:changes. The new issuer's own signing client pays its actual
    forgery risk. No security premise for a previous authentication method. -/
def changeIssuance : Prop :=
  ∀ {c : Commitment} {L N : Nat} (f : Family c L N) (ms : f.Members)
    (q : (f.game ms).Rules) (F : Cost), (f.game ms).Knowledge q F →
    ∀ (new : Side f ms) (g : Early new.installation) (T : Type) (cap : Nat)
      (w : g.Wallet T cap) (b : new.installation.Classes g.key)
      (reader : g.Extract T → Prop)
      (client : Early.Forger (c := c) (a := new.auth) T cap → Prop) (C B : Cost),
    g.publicVectors → b.family = q → (new.installation.coreTrial g.key).Knowledge b.core C →
    c.Binding b.binding B →
    new.installation.closes g.key b (g.marginal w) (g.writer w) (fun e =>
      let r := new.installation.joint g.key e
      reader r ∧ client (g.forward w r)) →
    ∃ e : g.Extract T, reader e ∧ client (g.forward w e) ∧
      g.unsupported w ≤ g.miss w e ∧ g.miss w e ≤ C + F + B + g.forge (g.forward w e)

/-- §IV.E and §VI.A, tab:changes. The two projections are onto the retained
    family as one block and the extra member, at the final adversary class. -/
def extendKnowledge : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) (key : I → a.Key)
    (final : Nat) (bs : s.LocalScale key) (qs : Installation.Programs (s.trial key))
    (parts : Selection.Blocks (f.game s.members) 2) (C F e B : Nat → Cost),
    parts.qualifies (bs.get final).family ![F final,e final] →
    (s.coreTrial key).Knowledge (bs.get final).core (C final) →
    c.Binding (bs.get final).binding (B final) →
    (∀ (T : Type) (t : Law T) (p : s.Writer T), (qs.get final).writer T t p →
      s.closes key (bs.get final) t p (fun r => (qs.get final).reader T t p (s.ordinary key r))) →
    (s.trial key).Knowledge (qs.get final) (C final + F final + e final + B final)

/-- §IV.E, eq:issuance. Recheck all clients at the enlarged resource budget.
    The cap on actual wallet signing requests stays fixed. -/
def extendIssuance : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (g : Early s)
    (T : Type) (cap : Nat) (w : g.Wallet T cap) (final : Nat) (bs : s.LocalScale g.key)
    (reader : Installation.Access (g.Extract T))
    (client : Installation.Access (Early.Forger (c := c) (a := a) T cap))
    (parts : Selection.Blocks (f.game s.members) 2) (C F ε B : Nat → Cost),
    g.publicVectors →
    parts.qualifies (bs.get final).family ![F final,ε final] →
    (s.coreTrial g.key).Knowledge (bs.get final).core (C final) →
    c.Binding (bs.get final).binding (B final) →
    s.closes g.key (bs.get final) (g.marginal w) (g.writer w) (fun e =>
      reader.get final (s.joint g.key e) ∧ client.get final (g.forward w (s.joint g.key e))) →
    ∃ e : g.Extract T, reader.get final e ∧ client.get final (g.forward w e) ∧
      g.unsupported w ≤ g.miss w e ∧
      g.miss w e ≤ C final + F final + ε final + B final + g.forge (g.forward w e)

/-- §VI.A, selection at unchanged prices. A map here selects occurrences,
    so deletion cannot increase the total and a permutation preserves it. -/
def prices : Prop :=
  ∀ {n m : Nat} (fee : Fin n → Cost) (pick : Fin m → Fin n),
    Function.Injective pick →
    (∑ i, fee (pick i)) ≤ (∑ i, fee i) ∧
    (Function.Surjective pick → (∑ i, fee (pick i)) = ∑ i, fee i)

end CredProofs.Paper.EditRule

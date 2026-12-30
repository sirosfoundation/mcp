import CredProofs.Model.AdditionWallet
import CredProofs.Model.AdditionExample

/-! §IV.E and §VI. Supplement to the independent-setup results. Each
application uses the same canonical verified installation. The entire old
security argument may be reused on a projection of this fresh submission. -/
namespace CredProofs.Paper.Append
open Primitives Model Installation

/-- §IV.E, S1. Both public parameter splits are faithful, including reconstruction
    on supported parameters. The old tuple contains the commitment parameter. -/
def appendProjection : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)
    (key : I → a.Key),
    (d.left s key).faithful ∧ (d.right s key).faithful

/-- §IV.E, S2. Drop the additional occurrence on the very submission chosen after
    setup. No change of commitments, issuer, context, disclosures or retained proofs. -/
def appendAcceptanceProjection : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)
    (key : I → a.Key) h z, ((d.install s).openedTrial key).accepts h z →
    (s.openedTrial key).accepts (d.keepSetup s h) (d.keepSubmission s z) ∧
    d.star.accepts (h.2.2 0) (d.starSubmission s h z)

/-- §IV.E, S3. At a fixed eligible input the installed verifier, real presentation
    and public simulation agree with the honest attachment, including refusals. -/
def appendHonestCorrespondence : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)
    k x w (b : s.Simulator) (l : d.system.Simulator),
    (d.install s).eligible k x w →
    let y := (x.1,d.prior x.2)
    let p := d.atRequest x.2
    let a₀ := d.before w
    let v := w.auxiliary 0
    s.eligible k y a₀ ∧ p.valid y.2 a₀.messages v ∧
    (∀ z : s.View × d.system.View,
      (d.install s).verify k (d.joinView s z).1 x (d.joinView s z).2 ↔
      s.verify k z.1.1 y z.1.2 ∧ (p.edit s k y a₀ b v l).check z.1 z.2) ∧
    sameLaw ((d.install s).real x w) (d.joinView s <$> p.display s y a₀ v) ∧
    sameLaw ((d.install s).simulated (d.simulator s b l) x)
      (d.joinView s <$> p.simulate s y b l)

/-- §IV.E, S4. The retained suite and the independent member form exactly two blocks. -/
def appendBlocks_wired : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N}
    (d : Addition f) (ms : f.Members), (d.blocks ms).wired

/-- §IV.E, S5. Route A, use one joint retained reader at the final classes. -/
def appendKnowledge : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N}
    (d : Addition f) (ms : f.Members) q b z (F e : Cost),
    (d.blocks ms).closes q (d.rules ms b z) →
    (f.game ms).Knowledge b F → d.star.Knowledge z e →
    (d.family.game (d.members ms)).Knowledge q (F + e)

/-- §IV.E, S6. Route A, attach the core once at the final budget. -/
def appendSuitePresentation : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)
    (key : I → a.Key) (bs : (d.install s).Classes key)
    (q : ((d.install s).trial key).Rules) b z (C F e B : Cost),
    (d.blocks s.members).closes bs.family (d.rules s.members b z) →
    (f.game s.members).Knowledge b F → d.star.Knowledge z e →
    (s.coreTrial key).Knowledge bs.core C → c.Binding bs.binding B →
    (∀ (T : Type) (t : Law T) (p : (d.install s).Writer T), q.writer T t p →
      (d.install s).closes key bs t p (fun r =>
        q.reader T t p ((d.install s).ordinary key r))) →
    ((d.install s).trial key).Knowledge q (C + F + e + B)

/-- §IV.E, S7. Route A, derive the actual issuer client, keeping the signing cap. -/
def appendSuiteIssuance : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (d : Addition f)
    (g : Early s) (T : Type) (cap : Nat) (w : (d.issued g).Wallet T cap)
    (bs : (d.install s).Classes g.key) b z
    (permit : (d.issued g).Extract T → Prop)
    (client : Early.Forger (c := c) (a := a) T cap → Prop) (C F e B : Cost),
    g.publicVectors →
    (d.blocks s.members).closes bs.family (d.rules s.members b z) →
    (f.game s.members).Knowledge b F → d.star.Knowledge z e →
    (s.coreTrial g.key).Knowledge bs.core C → c.Binding bs.binding B →
    (d.install s).closes g.key bs ((d.issued g).marginal w) ((d.issued g).writer w)
      (fun r => let E := (d.install s).joint g.key r
                permit E ∧ client ((d.issued g).forward w E)) →
    ∃ E, permit E ∧ client ((d.issued g).forward w E) ∧
      (d.issued g).unsupported w ≤ (d.issued g).miss w E ∧
      (d.issued g).miss w E ≤ C + F + e + B + (d.issued g).forge ((d.issued g).forward w E)

/-- §IV.E, S8. When both returns are valid, retain the earlier evidence verbatim
    or return a binding conflict from at most the new arity many comparisons. -/
def appendEvidenceOrConflict : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)
    (key : I → a.Key) h z l r,
    ((d.install s).openedTrial key).accepts h z →
    (s.openedTrial key).valid (d.keepSetup s h) (d.keepSubmission s z) l →
    d.star.valid (h.2.2 0) (d.starSubmission s h z) r →
    (d.pairs z.1.2 l r).length = d.rule.arity ∧
    (d.before (d.extend l r).1,(d.extend l r).2) = l ∧
    (((d.install s).openedTrial key).valid h z (d.extend l r) ∨
      succeeds (c.conflict h.1) (d.report z.1.2 (some l,some r)))

/-- §IV.E, S9. Route B, preserve submitted openings. All earlier charges remain. -/
def appendOpenedKnowledge : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)
    (key : I → a.Key) q b z binding (K e B : Cost),
    (s.openedTrial key).Knowledge b K → d.star.Knowledge z e →
    c.Binding binding B → d.closed s key q b z binding →
    ((d.install s).openedTrial key).Knowledge q (K + e + B)

/-- §IV.E, S10. Preserve the joint distribution including the private successful
    log, the projected packet, the sampled nonce and the actual old reader return. -/
def projectWalletLaw : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (d : Addition f)
    (g : Early s) (T : Type) (cap : Nat) (w : (d.issued g).Wallet T cap)
    (E : g.Extract (d.system.Parameter × T)),
    sameLaw (d.projectedRun g w E)
      ((fun z => (z.1,z.2.1,z.2.2.1,g.writer (d.projectWallet g w) z.1 z.2.1,z.2.2.2)) <$>
        g.run (d.projectWallet g w) E)

/-- §IV.E, S11. Route B, use the actual previous logged miss on the projected
    wallet. Unlike a fresh issuer reduction, this adds no second forgery term. -/
def appendIssuedRecovery : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (d : Addition f)
    (g : Early s) (T : Type) (cap : Nat) (w : (d.issued g).Wallet T cap)
    (oldPermit : g.Extract (d.system.Parameter × T) → Prop)
    (permit : (d.issued g).Extract T → Prop) (E : g.Extract (d.system.Parameter × T))
    z binding (e B : Cost), g.publicVectors → oldPermit E →
    (∀ l, oldPermit l → d.issueClosed g w l z binding permit) →
    d.star.Knowledge z e → c.Binding binding B →
    ∃ R, permit R ∧ (d.issued g).unsupported w ≤ (d.issued g).miss w R ∧
      (d.issued g).miss w R ≤ g.miss (d.projectWallet g w) E + e + B

open Model.Examples Model.Examples.More in
/-- §VI.D, S12. The two suite writers are forced by the actual projections.
    One earlier accepted attribute is lost and another remains accepted. -/
def appendSeparation : Prop :=
  let game := d.family.game (d.members old.members)
  let earlier := f.game old.members
  c.Binding (fun _ => True) 0 ∧
  (old.openedTrial id).Knowledge (unrestricted _) 0 ∧
  d.star.Knowledge (unrestricted _) 0 ∧
  (enlarged.openedTrial id).Knowledge (unrestricted _) 0 ∧
  (∀ h, let good := submit (true,true) h ()
        (enlarged.openedTrial id).accepts h good ∧
        (enlarged.openedTrial id).valid h good (d.extend (evidence (true,true))
          ⟨fun _ => (true,true),fun _ => (),()⟩)) ∧
  (∀ h, let lost := submit (true,false) h ()
        let prev := d.keepSubmission old lost
        (old.openedTrial id).accepts (d.keepSetup old h) prev ∧
        (old.openedTrial id).valid (d.keepSetup old h) prev (evidence (true,false)) ∧
        ¬ (enlarged.openedTrial id).accepts h lost ∧
        ¬ ∃ w, (enlarged.openedTrial id).valid h lost w) ∧
  (∀ h, ¬ (enlarged.openedTrial id).accepts h (submit (false,true) h ())) ∧
  (∀ r, game.miss tape projected r = 1) ∧
  (∀ r, earlier.miss saved retained r = 1) ∧
  ∀ (bs : enlarged.Classes id) b z (ε : Cost), ε < 1 →
    enlarged.projects id bs (pure ()) (submit (false,true)) →
    ¬ game.Knowledge bs.family ε ∧
    ((d.blocks old.members).closes bs.family (d.rules old.members b z) →
      ¬ earlier.Knowledge b ε)

end CredProofs.Paper.Append

import CredProofs.Model.Contracts

/-! App. B.C. Optional route through an opening-preserving earlier extractor.
The converter sees only the two core parameters, common setup, question,
issuer, commitments, submitted core proof and optional local return. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Model
open Installation Primitives Classical
variable {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}
  (old new : Side f ms)

/-- App. B.C, no argument for a signing secret or a predicate proof. -/
abbrev Converter := old.core.Parameter → new.core.Parameter → c.Parameter →
  f.Request → new.Issuer → (Fin N → c.Word) → Option new.core.Proof →
  Option (CoreWitness c new.auth N) → old.Issuer × Option old.core.Proof

namespace Converter
variable (d : Converter old new) (ko : old.Issuer → old.auth.Key)
  (kn : new.Issuer → new.auth.Key)

/-- App. B.C, successful local extraction must preserve old acceptance,
    including issuer and context checks, for the same commitment vector. -/
def preserves : Prop :=
  ∀ ho hn u i q C π v, new.installation.aligned (kn i) (i,q) →
    new.core.accepts (kn i) hn u (coreInput (i,q) C) π →
    coreRelation new.auth (kn i) u (coreInput (i,q) C) v →
    let z := d ho hn u q i C π (some v)
    old.installation.aligned (ko z.1) (z.1,q) ∧
      old.core.accepts (ko z.1) ho u (coreInput (z.1,q) C) z.2

/-- App. B.C, expose the random seed in the translated prover's own tape. -/
structure Seed (T : Type) where
  Coin : Type
  draw : Law Coin
  run : new.core.Parameter → new.installation.CoreTape T → Coin →
    Option (CoreWitness c new.auth N)

variable {T : Type} (t : Law T) (p : new.installation.Writer T) (h : Seed new T)

/-- App. B.C, implement the actual admitted local reader at every input. -/
def realizes (e : (new.installation.coreTrial kn).Reader (new.installation.CoreTape T)) : Prop :=
  ∀ a x, sameLaw (h.run a x <$> h.draw) (e a x)

/-- App. B.C, only the new core parameter, original tape and seed are added. -/
abbrev Tape := new.core.Parameter × T × h.Coin

/-- App. B.C, independent sampling by the translated prover. -/
def tape : Law (Tape new h) := do return (← new.core.setup,← t,← h.draw)

/-- App. B.C, the remaining proofs and the commitment vector are unchanged. -/
def translate : old.installation.Writer (Tape new h) := fun pp x =>
  let z := p (pp.1,x.1,pp.2.2) x.2.1
  let v := h.run x.1 (pp.1,pp.2.2,x.2.1) x.2.2
  let y := d pp.2.1 x.1 pp.1 z.1.2 z.1.1 z.2.1 z.2.2.1 v
  ((y.1,z.1.2),z.2.1,y.2,z.2.2.2)

variable (r : (old.installation.openedTrial ko).Reader (Tape new h))

/-- App. B.C, synchronize the new local return with the old opening reader. -/
def both (pp : new.installation.Parameters) (x : T) :
    Law (Option (CoreWitness c new.auth N) × Option (Evidence f old.auth)) := do
  let b ← h.draw
  let v := h.run pp.2.1 (pp.1,pp.2.2,x) b
  return (v,← r (pp.1,← old.core.setup,pp.2.2) (pp.2.1,x,b))

/-- App. B.C, keep the old auxiliaries and the new vector, credential and coins. -/
def read : (new.installation.openedTrial kn).Reader T := fun pp x => do
  let z ← both old new ko h r pp x
  return do
    let l ← z.1
    let v ← z.2
    return (⟨l.messages,l.credential,v.1.auxiliary⟩,l.coins)

/-- App. B.C, compare the actual openings on the submitted committed positions. -/
noncomputable def compare : c.Client := fun u => do
  let pp := (u,← new.core.setup,← f.setup ms)
  let x ← t
  let q := (p pp x).1.2
  let z ← both old new ko h r pp x
  return do
    let l ← z.1
    let v ← z.2
    let pairs := List.ofFn fun j : Fin N =>
      ((l.messages (q.positions j),l.coins j),(v.1.messages (q.positions j),v.2 j))
    pairs.find? fun pair => decide (pair.1.1 ≠ pair.2.1)

/-- App. B.C, separate resource hypotheses for each of the actual clients. -/
def closed (a : (new.installation.coreTrial kn).Rules)
    (b : (old.installation.openedTrial ko).Rules) (binding : c.Client → Prop)
    (permit : (new.installation.openedTrial kn).Reader T → Prop) : Prop :=
  a.writer _ (new.installation.coreTape t) (new.installation.submitCore kn p) ∧
  ∀ e, a.reader _ (new.installation.coreTape t) (new.installation.submitCore kn p) e →
    ∃ h : Seed new T, realizes new kn h e ∧
      b.writer _ (tape new t h) (translate old new d p h) ∧
      ∀ r, b.reader _ (tape new t h) (translate old new d p h) r →
        binding (compare old new ko t p h r) ∧ permit (read old new ko kn h r)

end Converter
end CredProofs.Model

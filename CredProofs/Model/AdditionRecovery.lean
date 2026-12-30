import CredProofs.Model.Addition
import CredProofs.Model.Extensions

/-! §IV.E, §VI.A. Recovery from the earlier presentation and one native
member. No core or predicate guarantee is part of the closure condition. -/
namespace CredProofs.Model.Addition
open Primitives Installation Selection
variable {c : Commitment} {L N : Nat} {f : Family c L N}
  {I : Type} {a : Authentication c.Message I L} (d : Addition f)
  (s : Installation f a)

/-- §IV.E, delete only the additional proof parameter. -/
def keepSetup (h : (d.install s).Parameters) : s.Parameters :=
  (h.1,h.2.1,fun j => h.2.2 j.succ)

/-- §IV.E, insert the independent member parameter. -/
def expand (h : s.Parameters) (v : d.system.Parameter) : (d.install s).Parameters :=
  (h.1,h.2.1,d.pack s.members h.2.2 v)

/-- §IV.E, keep the same issuer, disclosures, context, commitments and core proof. -/
def keepSubmission (z : (d.install s).Submission) : s.Submission :=
  ((z.1.1,d.prior z.1.2),z.2.1,z.2.2.1,fun j => z.2.2.2 j.succ)

/-- §IV.E, project on the selected coordinates of the submitted commitments. -/
def starSubmission (h : (d.install s).Parameters) (z : (d.install s).Submission) : d.star.Output :=
  (h.1,(d.atRequest z.1.2).question (d.prior z.1.2) z.2.1,z.2.2.2 0)

/-- §IV.E, retain the earlier opening game. Only the extra parameter joins its tape. -/
def left (key : I → a.Key) :
    Projection ((d.install s).openedTrial key) (s.openedTrial key) where
  Other := d.system.Parameter
  draw := d.system.setup
  split h := (d.keepSetup s h,h.2.2 0)
  merge v := d.expand s v.1 v.2
  select _ := d.keepSubmission s

/-- §IV.E, the extra member receives its own challenge and no issuer secret. -/
def right (key : I → a.Key) :
    Projection ((d.install s).openedTrial key) d.star where
  Other := s.Parameters
  draw := s.setup
  split h := (h.2.2 0,d.keepSetup s h)
  merge v := d.expand s v.2 v.1
  select := d.starSubmission s

/-- §IV.E, keep every earlier opening and auxiliary witness. -/
def extend (w : Evidence f a) (r : d.star.Witness) : Evidence d.family a :=
  (⟨w.1.messages,w.1.credential,Fin.cases (motive := fun i =>
    (d.family.member i).Auxiliary) r.auxiliary w.1.auxiliary⟩,w.2)

/-- §IV.E, compare just the new member against the vector in the earlier result. -/
def pairs (q : d.family.Request) (w : Evidence f a) (r : d.star.Witness) :
    List (c.Opening × c.Opening) :=
  List.ofFn fun i : Fin d.rule.arity =>
    ((w.1.messages (q.positions (q.slots 0 i)),w.2 (q.slots 0 i)),r.values i,r.coins i)

/-- §IV.E, computation uses the two reader outputs, without validation or a log lookup. -/
def combine (o : Option (Evidence f a) × Option d.star.Witness) : Option (Evidence d.family a) :=
  o.1.bind fun w => o.2.map (d.extend w)

/-- §IV.E, the first unequal value pair is returned to the binding experiment. -/
noncomputable def report (q : d.family.Request)
    (o : Option (Evidence f a) × Option d.star.Witness) : Option (c.Opening × c.Opening) :=
  open Classical in
  do
    let x ← o.1
    let y ← o.2
    (d.pairs q x y).find? fun z => decide (z.1.1 ≠ z.2.1)

variable {T : Type} (key : I → a.Key)

/-- §IV.E, the old reader gets the new proof parameter on its saved tape. -/
abbrev Old (T : Type) := (s.openedTrial key).Reader (d.system.Parameter × T)

/-- §IV.E, the additional reader sees the earlier public setup and original tape. -/
abbrev New (T : Type) := d.star.Reader (s.Parameters × T)

/-- §IV.E, actual returns for the same extended submission. -/
def both (l : d.Old s key T) (r : d.New s T) (h : (d.install s).Parameters) (t : T) :
    Law (Option (Evidence f a) × Option d.star.Witness) := do
  return (← (d.left s key).read l h t,← (d.right s key).read r h t)

/-- §IV.E, assemble the two unfiltered returns. -/
def reader (l : d.Old s key T) (r : d.New s T) :
    ((d.install s).openedTrial key).Reader T :=
  fun h t => d.combine <$> d.both s key l r h t

/-- §IV.E, a single report from the actual reader pair at the binding challenge. -/
noncomputable def client (t : Law T) (p : (d.install s).Writer T)
    (l : d.Old s key T) (r : d.New s T) : c.Client := fun u => do
  let h ← s.core.setup
  let y ← d.family.setup (d.members s.members)
  let v ← t
  let pp := (u,h,y)
  return d.report (p pp v).1.2 (← d.both s key l r pp v)

/-- §IV.E, both projections, the actual assembled reader and the extra binding client
    must qualify for the enlarged class. No security assertion occurs here. -/
def closed (final : ((d.install s).openedTrial key).Rules)
    (old : (s.openedTrial key).Rules) (added : d.star.Rules) (binding : c.Client → Prop) : Prop :=
  ∀ (T : Type) (t : Law T) (p : (d.install s).Writer T), final.writer T t p →
    old.writer _ ((d.left s key).tape t) ((d.left s key).writer p) ∧
    added.writer _ ((d.right s key).tape t) ((d.right s key).writer p) ∧
    ∀ (l : d.Old s key T) (r : d.New s T),
      old.reader _ ((d.left s key).tape t) ((d.left s key).writer p) l →
      added.reader _ ((d.right s key).tape t) ((d.right s key).writer p) r →
      final.reader T t p (d.reader s key l r) ∧ binding (d.client s key t p l r)

end CredProofs.Model.Addition

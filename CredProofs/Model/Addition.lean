import CredProofs.Model.Attachment
import CredProofs.Model.Selection

/-! §IV.E. The system at the new occurrence is fixed before setup.
Its slots and public argument are chosen with the actual request. Index
zero is new and the relative order of all previous occurrences is preserved. -/
namespace CredProofs.Model
open Primitives Installation Selection

/-- §IV.E, one independently provided proof system on the existing slots. -/
structure Addition {c : Commitment} {L N : Nat} (f : Family c L N) where
  rule : Predicate c.Message f.Context L
  system : (singletonMember f rule).MemberSystem (0 : Fin 1)

namespace Addition
variable {c : Commitment} {L N : Nat} {f : Family c L N}
  {I : Type} {a : Authentication c.Message I L} (d : Addition f)

/-- §IV.E, the chosen rule in its original local game. -/
abbrev native := singletonMember f d.rule

/-- §IV.E, the local challenger samples only the new proof parameter. -/
def star : Challenge := d.native.memberGame
  (Fin.cases (motive := d.native.MemberSystem) d.system (fun i => Fin.elim0 i)) (0 : Fin 1)

/-- §IV.E, extend the ordered list without allocating new commitments. -/
abbrev family : Family c L N :=
  ⟨f.Context, f.count + 1, Fin.cases d.rule f.member⟩

/-- §IV.E, erase just the new public argument and slot selection. -/
def prior (q : d.family.Request) : f.Request :=
  ⟨q.disclosed,q.positions,q.context,fun j => q.slots j.succ,fun j => q.input j.succ⟩

/-- §IV.E, recover the original honest extension interface at this request. -/
def atRequest (q : d.family.Request) : Attachment f :=
  ⟨d.rule,q.slots 0,q.input 0,d.system⟩

/-- §IV.E, reindex the original local algorithm without changing either of its programs. -/
def retained (ms : f.Members) (i : Fin f.count) : d.family.MemberSystem i.succ where
  Parameter := (ms i).Parameter
  Proof := (ms i).Proof
  setup := (ms i).setup
  prove h u x w := (ms i).prove h u ⟨x.indices,x.chosen,x.argument,x.context,x.all⟩
    ⟨w.values,w.coins,w.auxiliary⟩
  check k h u x := (ms i).check k h u ⟨x.indices,x.chosen,x.argument,x.context,x.all⟩

/-- §IV.E, reindex the new local algorithm without substituting a suite verifier. -/
def extra : d.family.MemberSystem 0 where
  Parameter := d.system.Parameter
  Proof := d.system.Proof
  setup := d.system.setup
  prove h u x w := d.system.prove h u ⟨x.indices,x.chosen,x.argument,x.context,x.all⟩
    ⟨w.values,w.coins,w.auxiliary⟩
  check k h u x := d.system.check k h u ⟨x.indices,x.chosen,x.argument,x.context,x.all⟩

/-- §IV.E, all component proofs remain separately observable. -/
def members (ms : f.Members) : d.family.Members :=
  Fin.cases (motive := d.family.MemberSystem) d.extra (d.retained ms)

/-- §IV.E, publish the same core and check its context on the retained request. -/
def install (s : Installation f a) : Installation d.family a where
  contextOK i q := s.contextOK i (d.prior q)
  core := s.core
  members := d.members s.members

/-- §IV.E, pack the two parameter draws into the actual ordered tuple. -/
def pack (ms : f.Members) (h : f.Parameters ms) (v : d.system.Parameter) :
    d.family.Parameters (d.members ms) :=
  Fin.cases (motive := fun i => (d.members ms i).Parameter) v h

/-- §IV.E, the retained block receives its native public input including the commitment setup. -/
def previous (ms : f.Members) :
    Projection (d.family.game (d.members ms)) (f.game ms) where
  Other := d.system.Parameter
  draw := d.system.setup
  split h := ((h.1,fun j => h.2 j.succ),h.2 0)
  merge v := (v.1.1,d.pack ms v.1.2 v.2)
  select _ z := (z.1,(d.prior z.2.1.1,z.2.1.2),fun j => z.2.2 j.succ)

/-- §IV.E, the new prover's tape also samples the old public parameters. -/
def additional (ms : f.Members) :
    Projection (d.family.game (d.members ms)) d.star where
  Other := (f.game ms).Public
  draw := (f.game ms).draw
  split h := (h.2 0,h.1,fun j => h.2 j.succ)
  merge v := (v.2.1,d.pack ms v.2.2 v.1)
  select _ z := (z.1,(d.atRequest z.2.1.1).question (d.prior z.2.1.1) z.2.1.2,z.2.2 0)

/-- §IV.E, join local evidence without performing a binding test inside the suite. -/
def assemble (w : f.Witness) (r : d.star.Witness) : d.family.Witness :=
  Fin.cases (motive := d.family.LocalWitness)
    ⟨r.values,r.coins,r.auxiliary⟩
    (fun j => ⟨(w j).values,(w j).coins,(w j).auxiliary⟩)

/-- §IV.E, retain the earlier suite as one block even if it has no individual readers. -/
def blocks (ms : f.Members) : Blocks (d.family.game (d.members ms)) 2 where
  part := Fin.cases (motive := fun _ : Fin 2 => Challenge) (f.game ms) (fun _ => d.star)
  project := Fin.cases (motive := fun i =>
    Projection (d.family.game (d.members ms)) (Fin.cases (motive := fun _ : Fin 2 => Challenge) (f.game ms) (fun _ => d.star) i))
    (d.previous ms) (fun _ => d.additional ms)
  assemble r := do return d.assemble (← r 0) (← r 1)

/-- §IV.E, the input rules belong to the old suite and to the genuine new member. -/
def rules (ms : f.Members) (b : (f.game ms).Rules) (z : d.star.Rules) :
    (i : Fin 2) → ((d.blocks ms).part i).Rules :=
  Fin.cases (motive := fun i => ((d.blocks ms).part i).Rules) b (fun _ => z)

/-- §IV.E, restrict a witness without changing the authentication. -/
def before (w : Witness d.family a) : Witness f a :=
  ⟨w.messages,w.credential,fun j => w.auxiliary j.succ⟩

/-- §IV.E, pack the simulated or real complete views, retaining both refusals. -/
def joinView (s : Installation f a) (v : s.View × d.system.View) : (d.install s).View :=
  ((v.1.1.1,v.1.1.2.1,d.pack s.members v.1.1.2.2 v.2.1),v.1.2.1,v.1.2.2.1,
    Fin.cases (motive := fun i => Option (d.members s.members i).Proof) v.2.2 v.1.2.2.2)

/-- §IV.E, an actual two-stage public simulator with no request at setup. -/
def simulator (s : Installation f a) (b : s.Simulator) (l : d.system.Simulator) :
    (d.install s).Simulator where
  setup := do
    let h ← b.setup
    return (h.1,h.2.1,d.pack s.members h.2.2 (← l.setup))
  run h x := do
    let y ← b.run (h.1,h.2.1,fun i => h.2.2 i.succ) (x.1,d.prior x.2)
    let z ← l.run (h.2.2 0) h.1 ((d.atRequest x.2).question (d.prior x.2) y.1)
    return (y.1,y.2.1,Fin.cases (motive := fun i =>
      Option (d.members s.members i).Proof) z y.2.2)

end Addition
end CredProofs.Model

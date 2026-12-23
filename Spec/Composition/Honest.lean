-- SPDX-License-Identifier: Apache-2.0
import Spec.Presentation.Algorithms

/-!
The credential provider's local observation retains its parameter and
proof. A family observer sees every parameter and proof, including any
visible refusal value. The statement includes the full commitment vector.
Each predicate only gets the openings of its own ordered selection.
-/

namespace Spec
open OracleComp OracleSpec ENNReal
noncomputable section
variable {F R U G Context : Type} {L N P : ℕ}
    (c : Commitment F R U G) (a : Core F R U G Context L N)
    (f : Family F R U G Context L N P)

def Core.view : View := a.method.view (Authenticates c a.verify)

def Family.slot (j : Fin P) : View :=
  (f.method j).view (f.localRelation c j)

abbrev Family.Output := ∀ j, f.Setup j × f.Proof j

/-- This particular assembled family uses independent local coins.
Its guarantee can be supplied for the tuple directly. -/
def Family.view : View where
  Common := U
  Statement := f.Statement
  Witness := f.Witness
  Output := f.Output
  valid u x w := f.reads c (u,x) w
  honest u x w := samples (Y := fun j => f.Setup j × f.Proof j) (fun j =>
    (f.slot c j).honest u (Request.inputAt f x.1 x.2 j) (w j))
  simulate u x := samples (Y := fun j => f.Setup j × f.Proof j) (fun j =>
    (f.slot c j).simulate u (Request.inputAt f x.1 x.2 j))
  accepts u x z := ∀ j, (f.slot c j).accepts u (Request.inputAt f x.1 x.2 j) (z j)

namespace Presentation

def values (x : Request f) (w : Witness a f) (u : U) (r : Fin N → R) : Fin N → G :=
  fun i => c.apply u (w.1 (x.committed i)) (r i)

def witnesses (x : Request f) (w : Witness a f) (r : Fin N → R) : f.Witness :=
  fun j => ((fun t => (w.1 (x.committed (x.pick j t)),r (x.pick j t))),w.2.2 j)

/-- Regroup the very same local parameter/proof pairs into the public packet. -/
def publish (u : U) (v : Fin N → G) (h : a.Setup × a.Proof) (t : f.Output) :
    Parameters a f × Packet a f :=
  ((u,Fin.cons (α := Slots a.Setup f.Setup) h.1 (fun j => (t j).1)),
    v,Fin.cons (α := Slots a.Proof f.Proof) h.2 (fun j => (t j).2))

end Presentation
end
end Spec
